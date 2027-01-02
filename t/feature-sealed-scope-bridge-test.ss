;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Executable verification of the Sealed Scope Bridge, Orthogonal Feature
;;; Protocols, and Pure Functional Subjective Profile Dispatch
;;; (`YuanxuProof.FeatureSystem.SealedScopeBridge`).
(import :std/test
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type Any List Object Record String Symbol Type. element?)
        (only-in :tao3k/yuanxu/module-system/feature/scope compose-module-features)
        (only-in :tao3k/yuanxu/module-system/source/publication
                 ModuleFeatureRefinementContract module-publication?)
        :tao3k/yuanxu/module-system/feature)

(export feature-sealed-scope-bridge-test)

(def (feature-error-code? expected)
  (lambda (exn)
    (and (feature.feature-extension-error? exn)
         (eq? (feature.FeatureExtensionError-code exn) expected))))

(def (noop-stage _kind _id thunk)
  (thunk))

(def ServerScopeContract
  (.cc (Record engine: [Symbol]
               routes: [(List Symbol)]
               handlers: [Object]
               codec: [Symbol])
       identity: 'test/server-scope))

(def (make-sealed-baseline)
  (.o engine: 'epoll
      routes: '(health)
      handlers: (.o health: 'ok)
      codec: 'json))

(def (make-extension-points)
  (.o routes: (.o policy: 'append contract: (List Symbol))
      handlers: (.o policy: 'union contract: Object)
      codec: (.o policy: 'override contract: Symbol)))

(def feature-sealed-scope-bridge-test
  (test-suite "feature-sealed-scope-bridge"

    ;; Publication & Feature contracts admit declarative extension-points / extends / over
    (test-case "publication and refinement contracts admit declarative extension schema"
      (def pub
        (.o identity: 'http
            core: (.o scope-contract: ServerScopeContract
                      exports: (make-sealed-baseline)
                      extension-points: (make-extension-points))))
      (check (module-publication? pub) => #t)
      (def feat
        (.o feature-id: 'tls
            owner-module-id: 'http
            extends: (.o routes: '(tls))
            over: (.o codec: 'cbor)
            exports: (.o cipher: 'tls13)))
      (check (element? ModuleFeatureRefinementContract feat) => #t))

    ;; Sealed Core compose-module-features enforces policies & preserves sealed slots
    (test-case "compose-module-features with extension-points enforces policies and seals Core"
      (def baseline (make-sealed-baseline))
      (def pts (make-extension-points))
      (def f-metrics
        (.o feature-id: 'metrics
            owner-module-id: 'http
            extends: (.o routes: '(metrics)
                         handlers: (.o metrics: 'prom))
            exports: (.o exporter: 'otlp)))
      (def f-cbor
        (.o feature-id: 'cbor
            owner-module-id: 'http
            requires: '(metrics)
            over: (.o codec: 'cbor)))
      (let-values (((composed contracts)
                    (compose-module-features baseline (list f-metrics f-cbor) noop-stage
                      extension-points: pts)))
        (check contracts => '())
        ;; Sealed Core slot `engine` untouched
        (check (.ref composed 'engine) => 'epoll)
        ;; Additive `append` & `union` policies combined cleanly
        (check (.ref composed 'routes) => '(health metrics))
        (check (.ref (.ref composed 'handlers) 'health) => 'ok)
        (check (.ref (.ref composed 'handlers) 'metrics) => 'prom)
        ;; Authorized `over:` on `'override` slot succeeded
        (check (.ref composed 'codec) => 'cbor)
        ;; Feature sub-object mounted under feature-id
        (check (.ref (.ref composed 'metrics) 'exporter) => 'otlp)
        ;; Active feature predicates via Gerbil v0.19.1 defspecializer
        (check (feature.active? composed 'metrics) => #t)
        (check (feature.active? composed 'cbor) => #t)
        (check (feature.active? composed 'grpc) => #f)))

    ;; Fail-closed: sealed Core refuses unconstrained `refine:` hook
    (test-case "sealed Core declaring extension-points refuses unconstrained refine:"
      (def rogue
        (.o feature-id: 'rogue
            owner-module-id: 'http
            refine: (lambda (scope) (.cc scope engine: 'hijacked))))
      (check-exception
        (compose-module-features (make-sealed-baseline) (list rogue) noop-stage
          extension-points: (make-extension-points))
        (feature-error-code? 'unconstrained-refine-forbidden)))

    ;; Fail-closed: Core omitting extension-points refuses declarative extends:/over:
    (test-case "default-closed Core omitting extension-points refuses declarative writes"
      (def decl-feat
        (.o feature-id: 'metrics
            owner-module-id: 'http
            extends: (.o routes: '(metrics))))
      (check-exception
        (compose-module-features (make-sealed-baseline) (list decl-feat) noop-stage)
        (feature-error-code? 'sealed-slot-override-forbidden)))

    ;; Fail-closed: sealed slot write & verb-policy mismatch rejected inside compose-module-features
    (test-case "compose-module-features rejects sealed slot write and verb-policy mismatch"
      (def bad-sealed
        (.o feature-id: 'bad-sealed
            owner-module-id: 'http
            extends: (.o engine: 'io-uring)))
      (check-exception
        (compose-module-features (make-sealed-baseline) (list bad-sealed) noop-stage
          extension-points: (make-extension-points))
        (feature-error-code? 'sealed-slot-override-forbidden))

      (def bad-verb
        (.o feature-id: 'bad-verb
            owner-module-id: 'http
            over: (.o routes: '(hijacked))))
      (check-exception
        (compose-module-features (make-sealed-baseline) (list bad-verb) noop-stage
          extension-points: (make-extension-points))
        (feature-error-code? 'policy-disallows-override)))

    ;; Orthogonal Feature Protocol (gerbil-poo OrthogonalProtocol): zero Core mutation & active gate
    (test-case "orthogonal feature protocol preserves sealed Core and gates on active feature"
      (def baseline (make-sealed-baseline))
      (def pts (make-extension-points))
      (def f-metrics
        (.o feature-id: 'metrics
            owner-module-id: 'http
            extends: (.o routes: '(metrics))))
      (let-values (((composed _contracts)
                    (compose-module-features baseline (list f-metrics) noop-stage
                      extension-points: pts)))
        (def target-req (.o identity: 'HttpRequest path: "/health"))
        (def p0 (feature.new-feature-protocol 'HttpObservability '((describe 1) (trace-span 1))))
        (def p1 (feature.extend-feature-protocol p0 'core 'describe '(HttpRequest)
                  (lambda (req) (list 'core (.ref req 'path)))))
        (def p2 (feature.extend-feature-protocol p1 'metrics 'trace-span '(HttpRequest)
                  (lambda (req) (list 'metrics-span (.ref req 'path)))))
        (def p-withdrawn
          (feature.new-feature-protocol 'HttpTracing '((export-trace 1))))
        (def p-withdrawn+
          (feature.extend-feature-protocol p-withdrawn 'jaeger 'export-trace '(HttpRequest)
            (lambda (req) (list 'jaeger (.ref req 'path)))))

        ;; Sealed Core slots remain 100% untouched by protocol extension
        (check (.ref composed 'engine) => 'epoll)
        (check (.slot? composed 'trace-span) => #f)
        ;; Core-owned & active-feature-owned protocol operations dispatch cleanly
        (check (feature.invoke-feature-protocol p2 composed 'describe target-req)
               => '(core "/health"))
        (check (feature.invoke-feature-protocol p2 composed 'trace-span target-req)
               => '(metrics-span "/health"))
        ;; Inactive/withdrawn feature protocol operation refuses fail-closed!
        (check-exception
          (feature.invoke-feature-protocol p-withdrawn+ composed 'export-trace target-req)
          (feature-error-code? 'inactive-feature-protocol))))

    ;; Subjective Profile Dispatch (gerbil-poo SubjectiveGeneric): pure nested restoration & Core fallback
    (test-case "subjective profile dispatch restores ambient profile and falls back to Core"
      (def CoreProfile (.o profile-id: 'core))
      (def ProdProfile (.o (:: @ CoreProfile) profile-id: 'production))
      (def CanaryProfile (.o (:: @ ProdProfile) profile-id: 'canary))
      (def UnknownProfile (.o profile-id: 'unknown))

      (def d0 (feature.new-profile-dispatch 'rate-limit 1 (lambda (route) (list 'core-default route 100))))
      (def d1 (feature.register-profile-handler d0 'production (lambda (route) (list 'prod route 5000))))
      (def d2 (feature.register-profile-handler d1 'canary (lambda (route) (list 'canary route 50))))

      ;; Direct subjective call + Core fallback for unregistered profile
      (check (feature.call-in-profile d2 UnknownProfile '/api) => '(core-default /api 100))
      (check (feature.call-in-profile d2 ProdProfile '/api) => '(prod /api 5000))
      (check (feature.call-in-profile d2 CanaryProfile '/api) => '(canary /api 50))

      ;; Nested pure functional profile switching restores outer profile cleanly (even across error)
      (let-values (((trace _updated)
                    (feature.run-with-profile-dispatch d2 ProdProfile
                      (lambda ()
                        (def before (feature.dispatch-in-profile '/api))
                        (def inner
                          (feature.with-profile CanaryProfile
                            (lambda () (feature.dispatch-in-profile '/api))))
                        (def after-error
                          (with-catch
                            (lambda (_) (feature.dispatch-in-profile '/api))
                            (lambda ()
                              (feature.with-profile CanaryProfile
                                (lambda () (error "simulated profile failure"))))))
                        (def after (feature.dispatch-in-profile '/api))
                        (list before inner after-error after)))))
        (check trace => '((prod /api 5000)
                          (canary /api 50)
                          (prod /api 5000)
                          (prod /api 5000)))))))
