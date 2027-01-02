;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Executable verification of Sealed Nested Feature Families, Static Witness
;;; Method Dictionaries, Unified Subjective Specializer Dispatch, Combination
;;; Combinators, and Plane A Core Subsystem Facades
;;; (`YuanxuProof.FeatureSystem.FamilyAndDictionary`).
(import :std/test
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type Any List Object Record Symbol)
        (prefix-in :clan/poo/mop/methods/combination comb.)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/families fam.)
        (prefix-in :clan/poo/mop/methods/family-contracts fc.)
        (prefix-in :clan/poo/mop/methods/retroactive retro.)
        (prefix-in :clan/poo/mop/methods/dictionaries dict.)
        (only-in :tao3k/yuanxu/module-system/feature/scope compose-module-features)
        :tao3k/yuanxu/module-system/feature
        :tao3k/yuanxu/graph
        :tao3k/yuanxu/ops
        :tao3k/yuanxu/observability
        :tao3k/yuanxu/profile-composition
        :tao3k/yuanxu/module-system/selection
        :tao3k/yuanxu/module-system/convergence
        :tao3k/yuanxu/module-system/schema
        :tao3k/yuanxu/module-system/loader
        :tao3k/yuanxu/module-system/catalog
        :tao3k/yuanxu/module-system/epoch)

(export feature-family-dictionary-test)

(def (feature-error-code? expected)
  (lambda (exn)
    (and (feature.feature-extension-error? exn)
         (eq? (feature.FeatureExtensionError-code exn) expected))))

(def (noop-stage _kind _id thunk)
  (thunk))

(def feature-family-dictionary-test
  (test-suite "feature-family-dictionary"

    ;; Sealed Nested Feature Families: C4 diamond sharing, replace barrier, SkewLens, & fail-closed guards
    (test-case "sealed nested feature families enforce extension-points, C4 diamond sharing, replace barrier, and SkewLens"
      (def collect-comb (proto.simple-method-combination comb.collect))
      (def core-fam
        (feature.new-core-feature-family
          'HttpCore
          (list
            (cons 'Engine
                  (lambda (_f) (.o kind: 'epoll workers: 4)))
            (cons 'Request
                  (lambda (f)
                    (.o proto: 'http1
                        make-response:
                        (lambda (self status-code)
                          (.o (:: @ (feature.feature-family-member f 'Response))
                              (status := status-code)
                              (from-proto := (.@ self proto)))))))
            (cons 'Response
                  (lambda (_f) (.o status: 200 encoding: 'plain)))
            (cons 'Codec
                  (lambda (_f) (.o wire: 'json legacy: #t)))
            (cons 'audit-trail
                  (lambda (_f) (comb.item (lambda (x) (list 'core x))))))
          extension-points:
          (list (cons 'Request 'extend)
                (cons 'Response 'extend)
                (cons 'Codec 'replace)
                (cons 'audit-trail (cons 'combine collect-comb)))))

      ;; Fail-closed: extending a sealed member (`Engine`) is refused
      (check-exception
        (feature.extend-feature-family core-fam 'BadEngine
          (list (list 'Engine 'extend (lambda (_f) (.o kind: 'io-uring)))))
        (feature-error-code? 'sealed-family-member-forbidden))

      ;; Fail-closed: non-monotonic `replace` on an `'extend`-only member (`Request`) is refused
      (check-exception
        (feature.extend-feature-family core-fam 'BadReplace
          (list (list 'Request 'replace (lambda (_f) (.o proto: 'hijacked)))))
        (feature-error-code? 'family-policy-disallows-replace))

      ;; Fail-closed: refocusing sealed `Engine` via SkewLens is refused
      (check-exception
        (feature.focus-feature-family-member core-fam 'Engine
          (lambda (old) (fam.poi-mix (.o kind: 'hijacked) old)))
        (feature-error-code? 'sealed-family-member-forbidden))

      ;; Two independent Feature families extending Core form a diamond
      (def tls-fam
        (feature.extend-feature-family core-fam 'TlsFeature
          (list (list 'Request 'extend (lambda (_f) (.o tls?: #t)))
                (list 'Response 'extend (lambda (_f) (.o hsts?: #t)))
                (list 'audit-trail 'combine (lambda (_f) (comb.item (lambda (x) (list 'tls x))))))))

      (def metrics-fam
        (feature.extend-feature-family core-fam 'MetricsFeature
          (list (list 'Response 'extend (lambda (_f) (.o traced?: #t)))
                (list 'audit-trail 'combine (lambda (_f) (comb.item (lambda (x) (list 'metrics x))))))))

      ;; C4 diamond composition merges both branches without duplicating Core
      (def prod-fam
        (feature.compose-feature-families 'ProdHttp (list tls-fam metrics-fam)
          contributions:
          (list (list 'audit-trail 'combine (lambda (_f) (comb.item (lambda (x) (list 'prod x))))))))

      (check (feature.feature-family-precedence-names prod-fam)
             => '(ProdHttp TlsFeature MetricsFeature HttpCore))

      ;; Native :std/interface PooNestedFamily
      (def fam-iface (feature.feature-family-interface prod-fam))
      (using (fam-iface : fam.PooNestedFamily)
        (check (fam-iface.fam-name) => 'ProdHttp)
        (check (and (memq 'Engine (fam-iface.fam-member-names)) #t) => #t))

      ;; Sealed Core member `Engine` untouched; mutual late binding resolves full diamond `Response`
      (def engine (feature.feature-family-member prod-fam 'Engine))
      (check (.@ engine kind) => 'epoll)
      (check (.@ engine workers) => 4)

      (def req (feature.feature-family-member prod-fam 'Request))
      (def resp ((.@ req make-response) req 201))
      (check (.@ resp status) => 201)
      (check (.@ resp from-proto) => 'http1)
      (check (.@ resp hsts?) => #t)
      (check (.@ resp traced?) => #t)

      ;; Diamond sharing: Core `Response` appears once (3 total contributors, not 4)
      (check (length (feature.feature-family-member-contributions prod-fam 'Response)) => 3)
      (check ((feature.feature-family-member prod-fam 'audit-trail) 'req)
             => '((prod req) (tls req) (metrics req) (core req)))

      ;; Authorized non-monotonic `replace` barrier on `Codec` cuts off Core's `legacy` slot
      (def cbor-fam
        (feature.extend-feature-family prod-fam 'CborCodec
          (list (list 'Codec 'replace (lambda (_f) (.o wire: 'cbor version: 2))))))
      (def cbor-codec (feature.feature-family-member cbor-fam 'Codec))
      (check (.@ cbor-codec wire) => 'cbor)
      (check (.@ cbor-codec version) => 2)
      (check (.slot? cbor-codec 'legacy) => #f)

      ;; SkewLens refocusing on authorized `'extend` member `Response`
      (def refocused
        (feature.focus-feature-family-member prod-fam 'Response
          (lambda (old-resp) (fam.poi-mix (.o compressed?: #t) old-resp))))
      (def refocused-resp (feature.feature-family-member refocused 'Response))
      (check (.@ refocused-resp compressed?) => #t)
      (check (.@ refocused-resp hsts?) => #t)
      (check (.@ refocused-resp traced?) => #t))

    ;; Static Witness MethodDictionary extraction: parity, active-feature pruning, & sealing
    (test-case "feature-protocol->dictionary extracts sealed witness with active-feature pruning and dynamic parity"
      (def baseline (.o engine: 'epoll routes: '(health)))
      (def pts (.o routes: (.o policy: 'append contract: (List Symbol))))
      (def f-metrics (.o feature-id: 'metrics owner-module-id: 'http extends: (.o routes: '(metrics))))
      (let-values (((composed _contracts)
                    (compose-module-features baseline (list f-metrics) noop-stage
                      extension-points: pts)))
        (def target-req (.o identity: 'HttpRequest path: "/health"))
        (def p0 (feature.new-feature-protocol 'HttpOps
                  '((describe 1) (trace-span 1) (export-jaeger 1))))
        (def p1 (feature.extend-feature-protocol p0 'core 'describe '(HttpRequest)
                  (lambda (req) (list 'core (.ref req 'path)))))
        (def p2 (feature.extend-feature-protocol p1 'metrics 'trace-span '(HttpRequest)
                  (lambda (req) (list 'metrics (.ref req 'path)))))
        (def p3 (feature.extend-feature-protocol p2 'jaeger 'export-jaeger '(HttpRequest)
                  (lambda (req) (list 'jaeger (.ref req 'path)))))

        (def witness (feature.feature-protocol->dictionary p3 composed '((HttpRequest))))
        (check (feature.feature-dictionary-sealed? witness) => #t)
        (check (feature.feature-dictionary-has? witness 'describe) => #t)
        (check (feature.feature-dictionary-has? witness 'trace-span) => #t)
        ;; Withdrawn/inactive feature op `export-jaeger` excluded from witness dictionary
        (check (feature.feature-dictionary-has? witness 'export-jaeger) => #f)

        ;; Exact static-vs-dynamic semantic parity
        (check (feature.feature-dictionary-call witness 'describe target-req)
               => (feature.invoke-feature-protocol p3 composed 'describe target-req))
        (check (feature.feature-dictionary-call witness 'trace-span target-req)
               => (feature.invoke-feature-protocol p3 composed 'trace-span target-req))

        ;; Native :std/interface PooMethodDictionary, specialized closure, & implicit scoping
        (def d-iface (feature.feature-dictionary-interface witness))
        (using (d-iface : dict.PooMethodDictionary)
          (check (d-iface.dict-protocol-name) => 'HttpOps)
          (check (d-iface.dict-call 'trace-span target-req) => '(metrics "/health")))
        (def direct-describe (feature.feature-dictionary-specialize witness 'describe))
        (check (direct-describe target-req) => '(core "/health"))
        (check (feature.call-with-feature-dictionary witness
                 (lambda () (feature.feature-dict-invoke 'trace-span target-req)))
               => '(metrics "/health"))

        ;; Sealed witness refuses mutation
        (check-exception
          (dict.dictionary-extend witness 'describe (lambda (_) 'hijacked))
          (lambda (_e) #t))))

    ;; Unified SubjectiveSpecializerGeneric Profile Dispatch & Combination Combinators
    (test-case "profile-dispatch supports EQL/predicate specializers, combination guards, and static witnesses"
      (def CoreProfile (.o profile-id: 'core tier: 'free))
      (def ProdProfile (.o (:: @ CoreProfile) profile-id: 'production tier: 'enterprise))
      (def CanaryProfile (.o (:: @ ProdProfile) profile-id: 'canary tier: 'enterprise))

      ;; Compositional MethodCombination: guard negative route weight, double admitted result
      (def guarded-comb
        (feature.compose-combination-transformers
          proto.StandardCombination.
          (lambda (c)
            (feature.map-result-combination c (lambda (n) (* n 2))))
          (lambda (c)
            (feature.guard-combination c
              (lambda (args) (and (pair? (cdr args)) (>= (cadr args) 0)))
              (lambda (_args) -1)))))

      (def d0 (feature.new-profile-dispatch 'quota 1
                (lambda (weight) (+ weight 10))
                combination: guarded-comb))
      (def d1 (feature.register-profile-handler d0 'production
                (lambda (weight) (+ weight 100))))
      (def d2 (feature.register-profile-handler d1
                (feature.predicate-specializer
                  (lambda (subj) (and (object? subj) (.slot? subj 'tier) (eq? (.ref subj 'tier) 'enterprise)))
                  base: (feature.prototype-specializer 'production))
                (lambda (weight) (+ weight 500))
                specializers: (list (feature.predicate-specializer (lambda (w) (> w 50))))))
      (def d3 (feature.register-profile-handler d2
                (feature.eql-specializer ProdProfile test: eq?)
                (lambda (_weight) 999)
                specializers: (list (feature.eql-specializer 77))))

      ;; Guard rejects negative weight before invoking wrapped combination
      (check (feature.call-in-profile d3 ProdProfile -5) => -1)
      ;; Prototype match: (10 + 100) * 2 = 220
      (check (feature.call-in-profile d3 ProdProfile 10) => 220)
      ;; Predicate match on subject + argument: (60 + 500) * 2 = 1120
      (check (feature.call-in-profile d3 CanaryProfile 60) => 1120)
      ;; EQL specializer strictly dominates predicate & prototype: 999 * 2 = 1998
      (check (feature.call-in-profile d3 ProdProfile 77) => 1998)
      ;; Static witness dictionary extraction parity
      (def pd-dict (feature.profile-dispatch->dictionary d3 '(production core) '(())))
      (check (feature.feature-dictionary-sealed? pd-dict) => #t)
      (check (feature.feature-dictionary-call pd-dict 'quota ProdProfile 77) => 1998)
      (check (feature.feature-dictionary-call pd-dict 'quota ProdProfile 10) => 220))

    ;; Structural Family Contracts (`FamilyContract.` + `PooFamilyContract`) & BETA/Newspeak Diagnostics
    (test-case "feature-family structural contracts enforce monotonicity, tree-only, slots, and BETA/Newspeak diagnostics"
      (def collect-comb (proto.simple-method-combination comb.collect))
      (def base-fam
        (feature.new-core-feature-family
          'RouterCore
          (list
            (cons 'Engine (lambda (_f) (.o kind: 'kqueue workers: 8)))
            (cons 'Codec (lambda (_f) (.o wire: 'json version: 1)))
            (cons 'trace (lambda (_f) (comb.item (lambda (x) (list 'core x))))))
          extension-points:
          (list (cons 'Codec 'replace)
                (cons 'trace (cons 'combine collect-comb)))
          suffix?: #t))
      (def mono-child
        (feature.extend-feature-family base-fam 'TlsRouter
          (list (list 'Codec 'extend (lambda (_f) (.o tls?: #t)))
                (list 'trace 'combine (lambda (_f) (comb.item (lambda (x) (list 'tls x))))))
          suffix?: #t))
      (def replaced-child
        (feature.extend-feature-family base-fam 'ProtoRouter
          (list (list 'Codec 'replace (lambda (_f) (.o wire: 'protobuf))))
          suffix?: #t))
      ;; C4 suffix constraint forbids a diamond over two distinct `suffix?: #t` parents
      (check-exception
        (feature.compose-feature-families 'BadSuffixDiamond (list mono-child replaced-child))
        error?)

      ;; Standard C4 diamond (non-suffix branches over shared Core base)
      (def diamond-base
        (feature.new-core-feature-family
          'DiamondCore
          (list (cons 'Engine (lambda (_f) (.o kind: 'kqueue workers: 8)))
                (cons 'Codec (lambda (_f) (.o wire: 'json version: 1)))
                (cons 'trace (lambda (_f) (comb.item (lambda (x) (list 'core x))))))
          extension-points:
          (list (cons 'Codec 'extend)
                (cons 'trace (cons 'combine collect-comb)))))
      (def diamond-left
        (feature.extend-feature-family diamond-base 'LeftRouter
          (list (list 'Codec 'extend (lambda (_f) (.o tls?: #t))))))
      (def diamond-right
        (feature.extend-feature-family diamond-base 'RightRouter
          (list (list 'Codec 'extend (lambda (_f) (.o gzip?: #t))))))
      (def diamond-fam
        (feature.compose-feature-families 'ProdRouter (list diamond-left diamond-right)))

      ;; BETA suffix & Newspeak flattened-mixin diagnostics
      (check (feature.feature-family-monotonic? mono-child) => #t)
      (check (feature.feature-family-tree-dag? mono-child) => #t)
      (check (feature.feature-family-matches-beta-suffix? mono-child) => #t)
      (check (feature.feature-family-matches-newspeak-mixins? mono-child) => #t)
      (check (feature.feature-family-monotonic? replaced-child) => #f)
      (check (feature.feature-family-tree-dag? diamond-fam) => #f)
      (check (feature.feature-family-matches-newspeak-mixins? diamond-fam) => #f)

      ;; Structural FamilyContract verifying prototype slots, combined op, monotonicity, and tree DAG
      (def strict-contract
        (feature.new-feature-family-contract 'StrictRouterContract
          (list (feature.feature-member-contract 'Engine
                  mode: 'prototype
                  slots: (list (cons 'kind symbol?) (cons 'workers integer?)))
                (feature.feature-member-contract 'Codec
                  mode: 'prototype
                  slots: (list (cons 'wire symbol?) (cons 'version integer?)))
                (feature.feature-member-contract 'trace mode: 'combined))
          monotonic?: #t
          all-suffix?: #t
          tree-only?: #t))

      ;; Native :std/interface PooFamilyContract
      (def c-iface (feature.feature-family-contract-interface strict-contract))
      (using (c-iface : fc.PooFamilyContract)
        (check (c-iface.contract-name) => 'StrictRouterContract)
        (check (c-iface.contract-conforms? (feature.feature-family-family mono-child)) => #t))

      (check (feature.feature-family-conforms? strict-contract mono-child) => #t)
      (check (feature.assert-feature-family-conforms! strict-contract mono-child) => mono-child)

      ;; Fail-closed: non-monotonic `replace` child violates `monotonic?: #t` and drops `version` slot
      (check (feature.feature-family-conforms? strict-contract replaced-child) => #f)
      (check-exception
        (feature.assert-feature-family-conforms! strict-contract replaced-child)
        (feature-error-code? 'family-contract-violation))

      ;; Fail-closed: diamond composition violates `tree-only?: #t`
      (check (feature.feature-family-conforms? strict-contract diamond-fam) => #f)
      (check-exception
        (feature.assert-feature-family-conforms! strict-contract diamond-fam)
        (feature-error-code? 'family-contract-violation)))

    ;; Pure Functional Retroactive Feature Suites (Eager Snapshot vs Lazy Open-Recursion + Scope Exclusion)
    (test-case "feature-suite enforces sealed ops, scope exclusion, eager isolation, and lazy mutual recursion"
      (def lazy-forced-count 0)
      (def core-eval
        (feature.feature-retro-method 'eval
          (lambda (args) (pair? args))
          (lambda (self _next expr)
            (if (and (pair? expr) (eq? (car expr) 'add))
              (+ (feature.invoke-feature-suite self 'eval (cadr expr))
                 (feature.invoke-feature-suite self 'eval (caddr expr)))
              (feature.invoke-feature-suite self 'atom expr)))
          rank: 10 qualifier: 'primary tag: 'core-eval))
      (def core-atom
        (feature.feature-retro-method 'atom
          (lambda (args) (pair? args))
          (lambda (_self _next x) (if (number? x) x 0))
          rank: 10 qualifier: 'primary tag: 'core-atom))
      (def core-kernel
        (feature.feature-retro-method 'kernel-id
          (lambda (_args) #t)
          (lambda (_self _next) 'yuanxu-core)
          rank: 10 qualifier: 'primary tag: 'core-kernel))

      (def base-suite
        (feature.new-core-feature-suite 'EvalEngine
          (list 'eval 'atom 'kernel-id)
          (list core-eval core-atom core-kernel)
          extension-points: (list 'eval 'atom)))

      ;; Fail-closed: extending sealed `kernel-id` from a feature is refused
      (check-exception
        (feature.extend-feature-suite base-suite 'rogue 'kernel-id
          (lambda (_args) #t)
          (lambda (_self _next) 'hijacked)
          qualifier: 'primary)
        (feature-error-code? 'sealed-suite-operation-forbidden))

      ;; Fail-closed: merging a suite attempting to attach a feature method to sealed `kernel-id` is refused
      (def rogue-suite
        (feature.extend-feature-suite
          (feature.new-core-feature-suite 'RogueSuite
            (list 'kernel-id) '() extension-points: (list 'kernel-id))
          'rogue 'kernel-id
          (lambda (_args) #t)
          (lambda (_self _next) 'hijacked)
          qualifier: 'primary))
      (check-exception
        (feature.merge-feature-suites base-suite rogue-suite)
        (feature-error-code? 'sealed-suite-operation-forbidden))

      ;; Build active/withdrawn scopes
      (def suite-baseline (.o engine: 'eval tags: '(core)))
      (def suite-pts (.o tags: (.o policy: 'append contract: (List Symbol))))
      (def f-sym (.o feature-id: 'symbol-ext owner-module-id: 'suite-mod extends: (.o tags: '(sym))))
      (let-values (((scope-with-sym _c1)
                    (compose-module-features suite-baseline (list f-sym) noop-stage
                      extension-points: suite-pts))
                   ((scope-core-only _c2)
                    (compose-module-features suite-baseline '() noop-stage
                      extension-points: suite-pts)))
        ;; Snapshot closed eagerly BEFORE retroactive extensions stays isolated
        (def eager-before (feature.close-feature-suite-eager base-suite scope-with-sym))
        (check (feature.invoke-feature-suite eager-before 'eval '(add 2 3)) => 5)
        (check (feature.invoke-feature-suite eager-before 'eval '(add x 3)) => 3)

        ;; Retroactively extend `atom` for `+symbol-ext` (and add a lazy unmatched handler + withdrawn `secret-ext`)
        (def ext1
          (feature.extend-feature-suite base-suite 'symbol-ext 'atom
            (lambda (args) (and (pair? args) (eq? (car args) 'x)))
            (lambda (_self _next _x) 40)
            rank: 50 qualifier: 'primary tag: 'sym-x))
        (def ext2
          (feature.extend-feature-suite ext1 'symbol-ext 'atom
            (lambda (args) (and (pair? args) (eq? (car args) 'never-matched)))
            (lambda ()
              (set! lazy-forced-count (+ lazy-forced-count 1))
              (lambda (_self _next _x) 999))
            rank: 60 qualifier: 'primary lazy?: #t tag: 'lazy-unmatched))
        (def ext3
          (feature.extend-feature-suite ext2 'secret-ext 'atom
            (lambda (args) (and (pair? args) (eq? (car args) 'x)))
            (lambda (_self _next _x) -999)
            rank: 100 qualifier: 'primary tag: 'withdrawn-secret))

        ;; Already-closed eager snapshot remains isolated from later extensions
        (check (feature.invoke-feature-suite eager-before 'eval '(add x 3)) => 3)

        ;; Lazy open-recursion closure routes Core `eval`'s recursive call to `atom`
        ;; through active `+symbol-ext` (40 + 3 = 43), excludes withdrawn `-secret-ext` (-999),
        ;; and NEVER forces the unmatched `lazy?: #t` method factory!
        (def lazy-active (feature.close-feature-suite-lazy ext3 scope-with-sym))
        (check (feature.invoke-feature-suite lazy-active 'eval '(add x 3)) => 43)
        (check lazy-forced-count => 0)

        ;; Reader-Monad scoping (`call-with-feature-suite` / `invoke-open-feature`) & native interfaces
        (check (feature.call-with-feature-suite lazy-active
                 (lambda () (feature.invoke-open-feature 'eval '(add x 7))))
               => 47)
        (def open-iface (feature.feature-suite-open-interface ext3))
        (using (open-iface : retro.PooOpenGenericSuite)
          (check (open-iface.suite-name) => 'EvalEngine))
        (def closed-iface (feature.feature-suite-closed-interface lazy-active))
        (using (closed-iface : retro.PooClosedGenericSuite)
          (check (closed-iface.closed-mode) => 'lazy)
          (check (closed-iface.closed-call 'kernel-id) => 'yuanxu-core))

        ;; Scope with `-symbol-ext` excludes `+symbol-ext` statically (falls back to Core 0 + 3 = 3)
        (def lazy-core-only (feature.close-feature-suite-lazy ext3 scope-core-only))
        (check (feature.invoke-feature-suite lazy-core-only 'eval '(add x 3)) => 3)

        ;; Eager close forces lazy method factories at closure time
        (def _eager-after (feature.close-feature-suite-eager ext3 scope-with-sym))
        (check lazy-forced-count => 1)))

    ;; Plane A Sibling Facades compile and expose canonical prefixed symbols
    (test-case "Plane A core subsystem facades export canonical prefixed bindings"
      (check (procedure? graph.yuanxu-graph-resolve) => #t)
      (check (procedure? ops.prepare-script-command) => #t)
      (check (procedure? obs.yuanxu-observation-admission-summary) => #t)
      (check (procedure? profile.yuanxu-profile-bundle) => #t)
      (check (procedure? selection.yuanxu-user-config?) => #t)
      (check (procedure? convergence.converge-assembly) => #t)
      (check (procedure? schema.yuanxu-contract-slot) => #t)
      (check (procedure? loader.make-yuanxu-module-load-path) => #t)
      (check (procedure? catalog.yuanxu-module-catalog-add) => #t)
      (check (procedure? epoch.capture-raw-file-stamp) => #t))))
