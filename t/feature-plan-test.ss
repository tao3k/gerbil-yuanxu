;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Executable verification of Feature Effective Plans (`:clan/poo/mop/methods/plan`),
;;; Static Profile-Time Guard Specialization, Audit Records, Instrumentation,
;;; and Complete Plane A Core Subsystem Facades
;;; (`YuanxuProof.FeatureSystem.EffectivePlanSoundness`).
(import :std/test
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type List Symbol)
        (prefix-in :clan/poo/mop/methods/combination comb.)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/plan plan.)
        (only-in :tao3k/yuanxu/module-system/feature/scope compose-module-features)
        :tao3k/yuanxu/module-system/feature
        :tao3k/yuanxu/admission
        :tao3k/yuanxu/composition
        :tao3k/yuanxu/configuration
        :tao3k/yuanxu/contribution
        :tao3k/yuanxu/object
        :tao3k/yuanxu/types
        :tao3k/yuanxu/utilities
        :tao3k/yuanxu/module-system/units
        :tao3k/yuanxu/module-system/projection
        :tao3k/yuanxu/module-system/observability
        :tao3k/yuanxu/module-system/graph)

(export feature-plan-test)

(def (feature-error-code? expected)
  (lambda (exn)
    (and (feature.feature-extension-error? exn)
         (eq? (feature.FeatureExtensionError-code exn) expected))))

(def (noop-stage _kind _id thunk)
  (thunk))

(def feature-plan-test
  (test-suite "feature-plan"

    ;; 1. Default-closed Core policy + scope filtering + algebraic optimization + Simula lowering
    (test-case "feature-operation-plan enforces sealed Core policy, filters inactive scopes, and optimizes IR"
      (def trace '())
      (def (log! evt) (set! trace (cons evt trace)))

      ;; Sealed by default: non-core extensions fail closed; core contributions always admitted
      (def sealed-op
        (feature.new-core-feature-operation-plan
          'core-verify
          (lambda (_next x) (log! (list 'core x)) (+ x 1))))
      (check-exception
        (feature.extend-feature-operation-plan sealed-op 'metrics
          (lambda (next x) (+ 10 (next x))))
        (feature-error-code? 'sealed-feature-plan-forbidden))
      (def sealed-with-core-before
        (feature.extend-feature-operation-plan sealed-op 'core
          (lambda (x) (log! (list 'core-before x)))
          qualifier: 'before))

      ;; Open Core operation: multiple feature layers + withdrawn feature exclusion
      (def open-op0
        (feature.new-core-feature-operation-plan
          'handle-request
          (lambda (_next x) (log! (list 'core-primary x)) (* x 2))
          extension-policy: 'open))
      (def open-op1
        (feature.extend-feature-operation-plan open-op0 'metrics
          (lambda (x) (log! (list 'metrics-before x)))
          qualifier: 'before))
      (def open-op2
        (feature.extend-feature-operation-plan open-op1 'metrics
          (lambda (x) (log! (list 'metrics-after x)))
          qualifier: 'after))
      (def open-op3
        (feature.extend-feature-operation-plan open-op2 'audit
          (lambda (next x) (log! (list 'audit-around-in x))
            (let (r (next (+ x 1)))
              (log! (list 'audit-around-out r))
              r))
          qualifier: 'around))

      ;; Compose active scope with ONLY `metrics` active (`audit` is inactive/withdrawn)
      (def baseline (.o engine: 'epoll routes: '(health)))
      (def pts (.o routes: (.o policy: 'append contract: (List Symbol))))
      (def f-metrics (.o feature-id: 'metrics owner-module-id: 'http extends: (.o routes: '(metrics))))
      (let-values (((scope-metrics _contracts)
                    (compose-module-features baseline (list f-metrics) noop-stage
                      extension-points: pts)))
        ;; `audit` is excluded; `metrics` and `core` remain active
        (check (feature.feature-operation-plan-excluded-owners open-op3 scope-metrics) => '(audit))
        (check (and (memq 'metrics (feature.feature-operation-plan-active-owners open-op3 scope-metrics)) #t)
               => #t)

        ;; Lower raw vs optimized EffectivePlan: dead empty `around` chain eliminated
        (def raw-plan (feature.lower-feature-operation-plan open-op3 scope-metrics optimize?: #f))
        (def opt-plan (feature.lower-feature-operation-plan open-op3 scope-metrics optimize?: #t))
        (check (feature.effective-plan? opt-plan) => #t)
        (check (feature.feature-plan-has-around? opt-plan) => #f)
        (check (< (feature.feature-plan-node-count opt-plan)
                  (feature.feature-plan-node-count raw-plan))
               => #t)

        ;; Native Gerbil v0.19.1 PooEffectivePlan interface execution parity
        (set! trace '())
        (def iface (feature.feature-plan-interface opt-plan))
        (using (iface : plan.PooEffectivePlan)
          (check (iface.execute '(5)) => 10))
        (check (reverse trace)
               => '((metrics-before 5) (core-primary 5) (metrics-after 5)))

        ;; Sealed Core operation with core-only before runs cleanly
        (set! trace '())
        (def sealed-plan (feature.lower-feature-operation-plan sealed-with-core-before scope-metrics))
        (check (feature.execute-feature-plan sealed-plan '(7)) => 8)
        (check (reverse trace) => '((core-before 7) (core 7)))

        ;; Structured Human + LLM Plan Audit Record
        (def audit-rec (feature.feature-plan-audit-record open-op3 scope-metrics))
        (check (.@ audit-rec kind) => 'feature-plan-audit)
        (check (.@ audit-rec operation) => 'handle-request)
        (check (.@ audit-rec extension-policy) => 'open)
        (check (.@ audit-rec excluded-owners) => '(audit))
        (check (.@ audit-rec has-around?) => #f)
        (check (< (.@ audit-rec optimized-node-count) (.@ audit-rec raw-node-count)) => #t)
        (check (pair? (.@ audit-rec optimized-plan)) => #t)

        ;; Simula-from-Standard inverted lowering executes cleanly
        (set! trace '())
        (def sim-plan
          (feature.lower-feature-operation-plan open-op3 scope-metrics
            simula-order?: #t
            terminal: (lambda (x) (log! (list 'terminal x)) (+ x 100))))
        (check (feature.execute-feature-plan sim-plan '(5)) => 10)
        (check (reverse trace)
               => '((metrics-before 5) (core-primary 5) (metrics-after 5)))))

    ;; 2. Static Profile-Time Feature-Flag Guard Specialization
    (test-case "feature-flag-guard-plan statically folds active/inactive feature guards at assembly time"
      (def baseline (.o engine: 'epoll routes: '(health)))
      (def pts (.o routes: (.o policy: 'append contract: (List Symbol))))
      (def f-cache (.o feature-id: 'cache owner-module-id: 'http extends: (.o routes: '(cache))))
      (let-values (((scope-with-cache _c1)
                    (compose-module-features baseline (list f-cache) noop-stage extension-points: pts))
                   ((scope-without-cache _c2)
                    (compose-module-features baseline '() noop-stage extension-points: pts)))
        (def fast-branch (feature.feature-plan-const 'cache-hit-path))
        (def slow-branch (feature.feature-plan-const 'origin-fetch-path))

        ;; Statically active feature folds to `then-plan` with zero runtime guards
        (def active-folded
          (feature.feature-flag-guard-plan 'cache fast-branch slow-branch scope: scope-with-cache))
        (check (feature.feature-plan-has-guards? active-folded) => #f)
        (check (feature.feature-plan-pure-constant? active-folded) => #t)
        (check (feature.execute-feature-plan active-folded '()) => 'cache-hit-path)

        ;; Statically inactive/withdrawn feature folds to `else-plan` with zero runtime guards
        (def inactive-folded
          (feature.feature-flag-guard-plan 'cache fast-branch slow-branch scope: scope-without-cache))
        (check (feature.feature-plan-has-guards? inactive-folded) => #f)
        (check (feature.feature-plan-pure-constant? inactive-folded) => #t)
        (check (feature.execute-feature-plan inactive-folded '()) => 'origin-fetch-path)

        ;; Dynamic guard (no static scope) preserves guard node and dispatches on runtime scope arg
        (def dynamic-guarded
          (feature.feature-flag-guard-plan 'cache fast-branch slow-branch))
        (check (feature.feature-plan-has-guards? dynamic-guarded) => #t)
        (check (feature.execute-feature-plan dynamic-guarded (list scope-with-cache)) => 'cache-hit-path)
        (check (feature.execute-feature-plan dynamic-guarded (list scope-without-cache)) => 'origin-fetch-path)))

    ;; 3. Non-Intrusive Phase Instrumentation, PlanCombination., & `with-feature-plan-rewrite`
    (test-case "instrument-feature-plan, PlanCombination., and with-feature-plan-rewrite preserve values and trace phases"
      (def events '())
      (def (record! e) (set! events (cons e events)))
      (def base-plan (feature.feature-plan-call (lambda (x) (* x 3)) label: 'triple))
      (def traced-plan (feature.instrument-feature-plan record! base-plan))
      (check (feature.execute-feature-plan traced-plan '(7)) => 21)
      (check (reverse events) => '((enter call) (exit call)))

      ;; First-class PlanCombination + dynamic `with-feature-plan-rewrite` middleware
      (def scaled-comb
        (feature.make-feature-plan-combination
          'feature-scaled
          (lambda (contribs)
            (feature.optimize-feature-plan (plan.standard->plan contribs)))))
      (def double-pass
        (lambda (p) (feature.feature-plan-map-result (lambda (n) (* n 2)) p label: 'double)))
      (def contrib (list (comb.primary (lambda (_next x) (+ x 4)))))
      (def raw-comb-plan (plan.combination->plan scaled-comb contrib))
      (check (feature.execute-feature-plan raw-comb-plan '(6)) => 10)
      (def rewritten-fn
        (feature.with-feature-plan-rewrite (double-pass)
          (feature.compile-feature-plan raw-comb-plan)))
      (check (rewritten-fn '(6)) => 20)
      (def prepared-fn
        (feature.with-feature-plan-rewrite (double-pass)
          ((.@ scaled-comb .prepare) contrib)))
      (check (prepared-fn '(6)) => 20))

    ;; 4. Smoke-verify all remaining Plane A sibling facades (zero reverse `interface.ss` imports)
    (test-case "remaining Plane A sibling facades expose canonical prefixed bindings"
      (check (procedure? admission.source-diagnose-at) => #t)
      (check (procedure? composition.yuanxu-lineage-cycle?) => #t)
      (check (composition.yuanxu-lineage-cycle? '(a b a)) => #t)
      (check (procedure? config.config-defaults) => #t)
      (check (symbol? contribution.contribution-contract-id) => #t)
      (check (procedure? obj.poo-indexed-family) => #t)
      (check (types.valid-port? 8080) => #t)
      (check (types.valid-port? 0) => #f)
      (check (util.yuanxu-string-prefix? "yuanxu-" "yuanxu-plan") => #t)
      (check (procedure? units.make-module-unit) => #t)
      (check (procedure? projection.yuanxu-module-find-schema) => #t)
      (check (procedure? observability.make-yuanxu-module-diagnostic) => #t)
      (check (procedure? graph.module-closure) => #t))))
