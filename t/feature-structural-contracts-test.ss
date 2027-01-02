;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Executable verification of Yuanxu's Anti-Agent Structural Contracts,
;;; Default-Closed Core Extension Algebra, and Sibling Facade Dogfooding.
(import :std/test
        (only-in :clan/poo/number Integer)
        (only-in :clan/poo/type Any List Object Record String Symbol Type. element? validate)
        :tao3k/yuanxu/module-system/feature
        :tao3k/yuanxu/module-system/authoring
        :tao3k/yuanxu/modules/json-schema)

(export feature-structural-contracts-test)

(def (with-temp-dir thunk)
  (def dir (path-expand (string-append "yuanxu-contracts-" (number->string (random-integer 1000000000)))
                        (or (getenv "TMPDIR" #f) "/tmp")))
  (create-directory* dir)
  (unwind-protect
    (thunk dir)
    (with-catch void (lambda () (delete-file-or-directory dir #t)))))

(def (write-text! path content)
  (create-directory* (path-directory path))
  (call-with-output-file path (lambda (p) (display content p))))

(def (authoring-error-code? expected)
  (lambda (exn)
    (and (authoring.authoring-contract-error? exn)
         (eq? (authoring.AuthoringContractError-code exn) expected))))

(def (feature-error-code? expected)
  (lambda (exn)
    (and (feature.feature-extension-error? exn)
         (eq? (feature.FeatureExtensionError-code exn) expected))))

;;; Shared Core / Feature fixture builders

(def ServerConfigContract
  (Record protocol: [String constant: "http"]
          host: [String default: "127.0.0.1"]
          port: [Integer default: 8080]))

(def HttpCoreContract
  (Record engine: [Symbol]
          routes: [(List Symbol)]
          handlers: [Object]
          config: [ServerConfigContract]
          codec: [Symbol]))

(def (make-http-core-manifest)
  (.o identity: 'http
      tags: '(network server)
      core:
      (.o scope-contract: HttpCoreContract
          exports: (.o engine: 'epoll
                       routes: '(health)
                       handlers: (.o health: 'ok)
                       config: (.o protocol: "http" host: "127.0.0.1" port: 8080)
                       codec: 'json)
          extension-points:
          (.o routes: (.o policy: 'append contract: (List Symbol))
              handlers: (.o policy: 'union contract: Object)
              config: (.o policy: 'merge contract: ServerConfigContract)
              codec: (.o policy: 'override contract: Symbol)))))

(def feature-structural-contracts-test
  (test-suite "feature-structural-contracts"

    ;; Mandatory Sibling Facade & Plane A / Plane B Separation
    (test-case "layout contract rejects missing sibling facade, api.ss, mixed exports, reverse import"
      (with-temp-dir
        (lambda (root)
          ;; Missing sibling facade `<name>.ss` for Core
          (def bad-core (path-expand "server" root))
          (write-text! (path-expand "interface.ss" bad-core) "(export Server)\n")
          (write-text! (path-expand "types.ss" bad-core) "(export #t)\n")
          (write-text! (path-expand "objects.ss" bad-core) "(export #t)\n")
          (write-text! (path-expand "build.ss" bad-core) "(.def Build defbuild-script: (.o spec: '()))\n")
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout bad-core 'core))
            (authoring-error-code? 'missing-sibling-facade))

          ;; Add sibling facade -> now admitted!
          (write-text! (path-expand "server.ss" root)
                       "(import ./server/types)\n(export (prefix-out (import: ./server/types) server.))\n")
          (def ok-snap (authoring.inspect-module-layout bad-core 'core))
          (check (element? authoring.SiblingFacadeContract ok-snap) => #t)
          (check (authoring.module-layout-snapshot-name (validate authoring.SiblingFacadeContract ok-snap))
                 => "server")

          ;; Redundant `api.ss` forbidden
          (write-text! (path-expand "api.ss" bad-core) "(export #t)\n")
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout bad-core 'core))
            (authoring-error-code? 'redundant-api-middleman-forbidden))
          (delete-file (path-expand "api.ss" bad-core))

          ;; Mixed Plane A/B `(export (import: ...))` inside `interface.ss` forbidden
          (write-text! (path-expand "interface.ss" bad-core)
                       "(import ./types)\n(export (import: ./types))\n")
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout bad-core 'core))
            (authoring-error-code? 'mixed-plane-export-in-interface))
          (write-text! (path-expand "interface.ss" bad-core) "(export Server)\n")

          ;; Reverse import `<name>.ss -> ./<name>/interface` forbidden
          (write-text! (path-expand "server.ss" root)
                       "(import ./server/interface)\n(export #t)\n")
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout bad-core 'core))
            (authoring-error-code? 'reverse-import-facade-to-interface))
          (write-text! (path-expand "server.ss" root)
                       "(import ./server/types)\n(export (prefix-out (import: ./server/types) server.))\n")

          ;; Core missing `types.ss` schema refused
          (delete-file (path-expand "types.ss" bad-core))
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout bad-core 'core))
            (authoring-error-code? 'missing-core-schema-file)))))

    (test-case "lean Feature sub-module requires sibling facade + interface.ss and ZERO Core ceremony"
      (with-temp-dir
        (lambda (root)
          (def feat-dir (path-expand "features/metrics" root))
          (write-text! (path-expand "interface.ss" feat-dir) "(.def Feature identity: 'metrics)\n")
          (write-text! (path-expand "collector.ss" feat-dir) "(export collect)\n(def (collect) 42)\n")
          ;; Missing sibling `features/metrics.ss` is STILL rejected even for features!
          (check-exception
            (authoring.admit-layout! (authoring.inspect-module-layout feat-dir 'feature))
            (authoring-error-code? 'missing-sibling-facade))
          ;; Adding `features/metrics.ss` admits the lean Feature with ZERO types.ss/objects.ss/build.ss!
          (write-text! (path-expand "features/metrics.ss" root)
                       "(import ./metrics/collector)\n(export (prefix-out (import: ./metrics/collector) metrics.))\n")
          (def snap (authoring.inspect-module-layout feat-dir 'feature))
          (check (authoring.module-layout-snapshot-has-core-schema? snap) => #f)
          (check (authoring.module-layout-snapshot-has-core-objects? snap) => #f)
          (check (authoring.module-layout-snapshot-has-build-script? snap) => #f)
          (check (element? authoring.SiblingFacadeContract snap) => #t))))

    ;; Core & Feature Manifest Anti-Agent Contracts
    (test-case "Core and Feature manifest contracts block agent drift"
      (def core-manifest (make-http-core-manifest))
      (check (element? authoring.CoreModuleContract core-manifest) => #t)

      ;; Core extension-point absent from core.exports is refused
      (def bad-ext-core
        (.o identity: 'broken
            core: (.o scope-contract: HttpCoreContract
                      exports: (.ref (.ref core-manifest 'core) 'exports)
                      extension-points:
                      (.o ghost-slot: (.o policy: 'append contract: (List Symbol))))))
      (check-exception
        (authoring.admit-core-module! bad-ext-core)
        (authoring-error-code? 'undeclared-extension-point-slot))

      ;; Feature declaring `core:` is refused
      (check-exception
        (authoring.admit-feature-module! (.o identity: 'rogue core: (.o)))
        (authoring-error-code? 'feature-cannot-declare-core))

      ;; Feature smuggling unconstrained `refine:` is refused
      (check-exception
        (authoring.admit-feature-module! (.o identity: 'rogue refine: (lambda (s) s)))
        (authoring-error-code? 'unconstrained-refine-forbidden))

      ;; Feature identity != folder name is refused
      (check-exception
        (authoring.admit-feature-module! (.o identity: 'wrong-name) folder-name: 'metrics)
        (authoring-error-code? 'feature-identity-path-mismatch)))

    ;; Composition Guardrails (`Over`, `Extension`, `Override`, `constant:` Record field, Sealed Core)
    (test-case "default-closed Core & composition policy guardrails"
      (def core-manifest (make-http-core-manifest))

      ;; Sealed Core slot (`engine`) cannot be extended or overridden
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'hijack extends: (.o engine: 'io-uring)))
          '(hijack))
        (authoring-error-code? 'sealed-slot-override-forbidden))

      ;; `over:` is strictly FORBIDDEN on `'append` and `'union` slots
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'bad-over over: (.o routes: '(only-mine))))
          '(bad-over))
        (authoring-error-code? 'policy-disallows-override))

      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'bad-union-over over: (.o handlers: (.o custom: 'x))))
          '(bad-union-over))
        (authoring-error-code? 'policy-disallows-override))

      ;; `'union` refuses duplicate keys (against Core OR another Feature)
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'collide-core extends: (.o handlers: (.o health: 'hijacked))))
          '(collide-core))
        (feature-error-code? 'extension-key-conflict))

      ;; `'merge` protects `constant:` Record fields (`protocol: [String constant: "http"]`)
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'break-proto over: (.o config: (.o protocol: "ftp"))))
          '(break-proto))
        (feature-error-code? 'constant-field-override-forbidden))

      ;; Two causally incomparable `'override` features are REFUSED (`ambiguous-override-conflict`)
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'cbor over: (.o codec: 'cbor))
                (.o identity: 'msgpack over: (.o codec: 'msgpack)))
          '(cbor msgpack))
        (feature-error-code? 'ambiguous-override-conflict))

      ;; Sub-object `<core>.<flag>` namespace collision is REFUSED
      (check-exception
        (authoring.admit-composition!
          core-manifest
          (list (.o identity: 'routes exports: (.o helper: 1)))
          '(routes))
        (feature-error-code? 'feature-namespace-collision)))

    ;; Happy Path Composition: Append + Union + Merge + Causally Ordered Override + Withdrawal Dominance + Monotonic Contract
    (test-case "valid composition, causal override ordering, withdrawal dominance, and defspecializer active?"
      (def core-manifest (make-http-core-manifest))
      (def tls-feature
        (.o identity: 'tls
            implies: '(metrics)
            extends: (.o routes: '(tls-status)
                         handlers: (.o tls-status: 'ok))
            over: (.o config: (.o port: 8443)
                      codec: 'cbor)
            exports: (.o cert-mode: 'acme)
            contract: (Record config: [(Record port: [Integer])])))
      (def metrics-feature
        (.o identity: 'metrics
            extends: (.o routes: '(metrics)
                         handlers: (.o metrics: 'prometheus))
            exports: (.o format: 'openmetrics)))
      (def grpc-feature
        (.o identity: 'grpc
            requires: '(tls)
            over: (.o codec: 'protobuf)
            exports: (.o h2?: #t)))

      ;; Withdrawal `-metrics` dominates `tls implies: '(metrics)`!
      (let-values (((scope _contract plan)
                    (authoring.admit-composition!
                      core-manifest
                      (list tls-feature metrics-feature grpc-feature)
                      '(tls grpc)
                      requested-withdrawals: '(metrics))))
        (check (feature.plan-ready? plan) => #t)
        (check (feature.plan-active? plan 'tls) => #t)
        (check (feature.plan-active? plan 'grpc) => #t)
        (check (feature.plan-active? plan 'metrics) => #f)
        ;; Sealed slot untouched
        (check (.ref scope 'engine) => 'epoll)
        ;; Append preserved baseline prefix
        (check (.ref scope 'routes) => '(health tls-status))
        ;; Union preserved baseline + added disjoint key
        (check (.ref (.ref scope 'handlers) 'health) => 'ok)
        (check (.ref (.ref scope 'handlers) 'tls-status) => 'ok)
        ;; Merge updated mutable field while preserving constant `protocol` and untouched `host`
        (check (.ref (.ref scope 'config) 'protocol) => "http")
        (check (.ref (.ref scope 'config) 'host) => "127.0.0.1")
        (check (.ref (.ref scope 'config) 'port) => 8443)
        ;; Causally ordered `grpc` (requires `tls`) deterministically won `'override`
        (check (.ref scope 'codec) => 'protobuf)
        ;; Sub-objects mounted under `<core>.<flag>`
        (check (.ref (.ref scope 'tls) 'cert-mode) => 'acme)
        (check (.ref (.ref scope 'grpc) 'h2?) => #t)
        ;; Pure `feature.active?` and `feature.module-active?` (including typed `object` specializer path)
        (using (typed-scope scope : object)
          (check (feature.active? typed-scope 'tls) => #t)
          (check (feature.active? typed-scope 'grpc) => #t)
          (check (feature.active? typed-scope 'metrics) => #f))
        (let (exports (.o http: scope))
          (using (typed-exports exports : object)
            (check (feature.module-active? typed-exports 'http 'tls) => #t)
            (check (feature.module-active? typed-exports 'http 'metrics) => #f)
            (check (feature.module-active? typed-exports 'unknown 'tls) => #f)))))

    ;; Dogfood Verification: `modules/json-schema.ss` + `modules/json-schema/` passes SiblingFacadeContract!
    (test-case "dogfood modules/json-schema.ss passes SiblingFacadeContract and exports json-schema.*"
      (def snap (authoring.inspect-module-layout "modules/json-schema" 'core))
      (check (element? authoring.SiblingFacadeContract snap) => #t)
      (check (authoring.module-layout-snapshot-has-sibling-facade? snap) => #t)
      (check (authoring.module-layout-snapshot-sibling-imports-interface? snap) => #f)
      (check (authoring.module-layout-snapshot-interface-reexports-sibling? snap) => #f)
      (check (json-schema.schema-source? #t) => #t)
      (check (json-schema.schema-source? "not-a-schema") => #f))))
