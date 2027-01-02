;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Default-closed Feature Selection & Extension Policy Algebra.
;;; Implements the Lean 4 verified invariants in:
;;; - `YuanxuProof.FeatureSystem.Resolution`
;;; - `YuanxuProof.FeatureSystem.Extension`
;;; - `YuanxuProof.ModuleSystem.Authoring.StructuralContracts`
(import (only-in :gerbil/runtime/hash Table make-hash-table-eq)
        (only-in :std/error Error Error:::init! deferror-class)
        :std/interface
        :std/iter
        (only-in :std/list/list filter filter-map foldl delete-duplicates/hash)
        (only-in :std/string/symbol symbol<?)
        (only-in :clan/poo/type Type Type. define-type element? validate)
        (prefix-in :clan/poo/graph/schedule graph.)
        (prefix-in :clan/poo/graph/scc scc.)
        (only-in :clan/poo/graph/computation Computation.))

(export FeatureExtensionError FeatureExtensionError::t FeatureExtensionError?
        feature-extension-error? FeatureExtensionError-code
        (struct-out extension-point)
        (struct-out feature-module)
        (struct-out feature-diagnostic)
        (struct-out feature-plan)
        ExtensionPointTable ExtensionPointTable?
        FeatureModuleTable FeatureModuleTable?
        (interface-out ExtensionPolicy)
        append-policy append-policy? make-append-policy
        union-policy union-policy? make-union-policy
        merge-policy merge-policy? make-merge-policy
        override-policy override-policy? make-override-policy
        lookup-extension-policy
        parse-points
        check-verb-policy!
        resolve
        plan-ready?
        plan-active?
        compose
        scope-contract
        active? active?/object
        module-active? module-active?/object)

;;; Structured domain errors (Gerbil v0.19.1 `deferror-class`)

(def (init-feature-error! self (message : :string)
                          code: (code : :symbol := 'feature-error)
                          where: (where #f)
                          irritants: (irritants '()))
  (Error:::init! self message where: where irritants: irritants)
  (set! (@ self code) code))

(deferror-class FeatureExtensionError (code) feature-extension-error? init-feature-error!)

(def (raise-feature-error (where : :symbol) (code : :symbol) (message : :string) . irritants)
  (raise (FeatureExtensionError message code: code where: where irritants: irritants)))

;;; Sealed value carriers (Gerbil v0.19.1 `defstruct final: #t`)

(defstruct extension-point
  ((slot :- :symbol)
   (policy :- :symbol)
   (contract :- object)
   (constant-fields :- :list))
  final: #t transparent: #t)

(defstruct feature-module
  ((id :- :symbol)
   (owner :- :symbol)
   (requires :- :list)
   (implies :- :list)
   (conflicts :- :list)
   extends
   over
   contract
   exports)
  final: #t transparent: #t)

(defstruct feature-diagnostic
  ((code :- :symbol)
   (owner :- :symbol)
   (target :- :symbol)
   detail)
  final: #t transparent: #t)

(defstruct feature-plan
  ((order :- :list)
   (active :- :list)
   (withdrawn :- :list)
   (diagnostics :- :list))
  final: #t transparent: #t)

;;; Nominal typed tables (Gerbil v0.19.1 `definstance`)

(definstance ExtensionPointTable (Table :symbol extension-point))
(definstance FeatureModuleTable (Table :symbol feature-module))

;;; Native Gerbil v0.19.1 ExtensionPolicy interface & 4 sealed implementations

(interface ExtensionPolicy
  (policy-name) => :symbol
  (allows-over?) => :boolean
  (combine (slot : :symbol)
           (contract : object)
           baseline
           contribution
           (constant-fields : :list)))

(defstruct append-policy () final: #t transparent: #t)
(defstruct union-policy () final: #t transparent: #t)
(defstruct merge-policy () final: #t transparent: #t)
(defstruct override-policy () final: #t transparent: #t)

(def (validate-policy-value (where : :symbol) (slot : :symbol) (contract : object) value)
  (with-catch
    (lambda (cause)
      (raise-feature-error where 'contract-violation
                           "Extension slot value violates declared contract"
                           slot cause))
    (lambda () (validate contract value))))

(def (append-combine _self (slot : :symbol) (contract : object) baseline contribution (_constants : :list))
  (unless (and (list? baseline) (list? contribution))
    (raise-feature-error 'append-combine 'policy-payload-mismatch
                         "Append extension point requires list baseline and contribution"
                         slot baseline contribution))
  (validate-policy-value 'append-combine slot contract (append baseline contribution)))

(def (union-combine-objects (slot : :symbol) (contract : object) (baseline : object) (contribution : object))
  (def result
    (foldl (lambda (key acc)
             (when (.slot? acc key)
               (raise-feature-error 'union-combine 'extension-key-conflict
                                    "Union extension point refuses duplicate key"
                                    slot key))
             (.cc acc key (.ref contribution key)))
           baseline
           (.all-slots contribution)))
  (validate-policy-value 'union-combine slot contract result))

(def (union-combine-tables (slot : :symbol) (contract : object) baseline contribution)
  (def out (hash-copy baseline))
  (hash-for-each
    (lambda (key val)
      (when (hash-key? out key)
        (raise-feature-error 'union-combine 'extension-key-conflict
                             "Union extension point refuses duplicate key"
                             slot key))
      (hash-put! out key val))
    contribution)
  (validate-policy-value 'union-combine slot contract out))

(def (union-combine _self (slot : :symbol) (contract : object) baseline contribution (_constants : :list))
  (cond
    ((and (object? baseline) (object? contribution))
     (union-combine-objects slot contract baseline contribution))
    ((and (hash-table? baseline) (hash-table? contribution))
     (union-combine-tables slot contract baseline contribution))
    (else
     (raise-feature-error 'union-combine 'policy-payload-mismatch
                          "Union extension point requires matching POO objects or hash tables"
                          slot baseline contribution))))

(def (merge-combine _self (slot : :symbol) (contract : object) baseline contribution (constants : :list))
  (unless (and (object? baseline) (object? contribution))
    (raise-feature-error 'merge-combine 'policy-payload-mismatch
                         "Merge extension point requires POO object baseline and contribution"
                         slot baseline contribution))
  (def result
    (foldl (lambda (key acc)
             (when (memq key constants)
               (raise-feature-error 'merge-combine 'constant-field-override-forbidden
                                    "Merge extension point cannot override constant Record field"
                                    slot key))
             (.cc acc key (.ref contribution key)))
           baseline
           (.all-slots contribution)))
  (validate-policy-value 'merge-combine slot contract result))

(def (override-combine _self (slot : :symbol) (contract : object) _baseline contribution (_constants : :list))
  (validate-policy-value 'override-combine slot contract contribution))

(implement ExtensionPolicy append-policy
  (policy-name (lambda (_self) 'append))
  (allows-over? (lambda (_self) #f))
  (combine append-combine))

(implement ExtensionPolicy union-policy
  (policy-name (lambda (_self) 'union))
  (allows-over? (lambda (_self) #f))
  (combine union-combine))

(implement ExtensionPolicy merge-policy
  (policy-name (lambda (_self) 'merge))
  (allows-over? (lambda (_self) #t))
  (combine merge-combine))

(implement ExtensionPolicy override-policy
  (policy-name (lambda (_self) 'override))
  (allows-over? (lambda (_self) #t))
  (combine override-combine))

(def append-policy-instance (ExtensionPolicy (make-append-policy)))
(def union-policy-instance (ExtensionPolicy (make-union-policy)))
(def merge-policy-instance (ExtensionPolicy (make-merge-policy)))
(def override-policy-instance (ExtensionPolicy (make-override-policy)))

(def (lookup-extension-policy (policy : :symbol)) => ExtensionPolicy
  (case policy
    ((append) append-policy-instance)
    ((union) union-policy-instance)
    ((merge) merge-policy-instance)
    ((override) override-policy-instance)
    (else
     (raise-feature-error 'lookup-extension-policy 'invalid-extension-policy
                          "Unknown feature extension policy" policy))))

;;; Extension-point parsing & Record `constant:` field extraction

(def (extract-record-constant-fields (contract : object)) => :list
  (if (and (.slot? contract 'effective-slots)
           (object? (.ref contract 'effective-slots)))
    (let (eff (.ref contract 'effective-slots))
      (filter (lambda (name)
                (let (slot-desc (.ref eff name))
                  (and (object? slot-desc)
                       (.slot? slot-desc 'constant))))
              (.all-slots eff)))
    '()))

(def (parse-points (descriptor : object)) => ExtensionPointTable
  (def table (:> ExtensionPointTable (make-hash-table-eq)))
  (for (slot (.all-slots descriptor))
    (let (entry (.ref descriptor slot))
      (unless (and (object? entry) (.slot? entry 'policy) (.slot? entry 'contract))
        (raise-feature-error 'parse-points 'invalid-extension-point
                             "Extension point must declare policy: and contract:"
                             slot entry))
      (let ((policy (.ref entry 'policy))
            (contract (.ref entry 'contract)))
        (unless (symbol? policy)
          (raise-feature-error 'parse-points 'invalid-extension-policy
                               "Extension point policy must be a symbol" slot policy))
        ;; Validate policy name eagerly via lookup.
        (lookup-extension-policy policy)
        (unless (and (object? contract) (element? Type contract))
          (raise-feature-error 'parse-points 'invalid-extension-contract
                               "Extension point contract must be a POO Type" slot contract))
        (let* ((explicit (if (.slot? entry 'constant-fields)
                           (let (fields (.ref entry 'constant-fields))
                             (unless (and (list? fields) (andmap symbol? fields))
                               (raise-feature-error 'parse-points 'invalid-extension-point
                                                    "constant-fields must be a list of symbols"
                                                    slot fields))
                             fields)
                           '()))
               (inferred (extract-record-constant-fields contract))
               (constants (delete-duplicates/hash (append inferred explicit))))
          (hash-put! table slot (make-extension-point slot policy contract constants))))))
  table)

(def (check-verb-policy! (point : extension-point) (verb : :symbol) (feature-id : :symbol)) => :void
  (case verb
    ((extends) (void))
    ((over)
     (using (pol (lookup-extension-policy point.policy) :- ExtensionPolicy)
       (unless (pol.allows-over?)
         (raise-feature-error 'check-verb-policy! 'policy-disallows-override
                              "Composition verb over: is forbidden for additive extension policy"
                              feature-id point.slot point.policy))))
    (else
     (raise-feature-error 'check-verb-policy! 'invalid-composition-verb
                          "Composition verb must be extends or over" feature-id verb))))

;;; Pure withdrawal-dominant feature selection solver (`Resolution.lean`)

(def (dedupe-symbols (xs : :list)) => :list
  (delete-duplicates/hash xs))

(def (feature-causal-deps (feat : feature-module) active-table) => :list
  ;; A feature depends causally on its `requires` and on any active feature it `implies`
  ;; (excluding mutual requires already pointing the opposite way).
  (def reqs (filter (cut hash-key? active-table <>) feat.requires))
  (def imps (filter (lambda (g)
                      (and (hash-key? active-table g)
                           (not (eq? g feat.id))
                           (let (target (hash-ref active-table g))
                             (using (target :- feature-module)
                               (not (memq feat.id target.requires))))))
                    feat.implies))
  (dedupe-symbols (append reqs imps)))

(def (schedule-active-features (active-ids : :list) active-table)
  (def sorted-keys (list-sort symbol<? active-ids))
  (def codes
    (filter-map
      (lambda (id)
        (let* ((feat (hash-ref active-table id))
               (deps (feature-causal-deps feat active-table)))
          (and (pair? deps)
               (cons id (.cc Computation. reads: deps)))))
      sorted-keys))
  (def scheduled
    (with-catch
      (lambda (cause)
        (if (and (graph.failure? cause) (eq? (graph.failure-kind cause) 'cycle))
          #f
          (raise cause)))
      (lambda ()
        (graph.schedule-owned sorted-keys codes))))
  (if scheduled
    (values (graph.schedule-order scheduled) '())
    (let (part (scc.partition (graph.declaration sorted-keys codes)))
      (values '()
              (filter-map
                (lambda (group)
                  (let (key (car group))
                    (and (or (pair? (cdr group))
                             (memq key ((scc.partition-reads part) key)))
                         (make-feature-diagnostic 'dependency-cycle key key group))))
                (scc.partition-groups part))))))

(def (resolve (declared : FeatureModuleTable)
              (requested-adds : :list)
              (requested-withdrawals : :list := '()))
  => feature-plan
  (def adds (dedupe-symbols requested-adds))
  (def withdrawals (dedupe-symbols requested-withdrawals))
  (def diagnostics '())
  (def (emit! code owner target detail)
    (set! diagnostics (cons (make-feature-diagnostic code owner target detail) diagnostics)))
  (def withdrawn-set (make-hash-table-eq))
  (for (w withdrawals)
    (if (hash-key? declared w)
      (hash-put! withdrawn-set w #t)
      (emit! 'undeclared-feature w w 'withdrawal)))
  (def active-table (make-hash-table-eq))
  (for (a adds)
    (cond
      ((not (hash-key? declared a))
       (emit! 'undeclared-feature a a 'addition))
      ((hash-key? withdrawn-set a)
       (emit! 'contradictory-selection a a #f))
      (else
       (hash-put! active-table a (hash-ref declared a)))))
  ;; Withdrawal-dominant monotonic `implies:` fixed-point closure.
  ;; Withdrawn features can NEVER be re-enabled by `implies:`.
  (let closure ()
    (def added? #f)
    (hash-for-each
      (lambda (fid feat)
        (using (feat :- feature-module)
          (for (implied feat.implies)
            (cond
              ((hash-key? withdrawn-set implied) (void))
              ((not (hash-key? declared implied))
               (emit! 'undeclared-implied-feature fid implied #f))
              ((not (hash-key? active-table implied))
               (hash-put! active-table implied (hash-ref declared implied))
               (set! added? #t))))))
      (hash-copy active-table))
    (when added? (closure)))
  (def active-ids (list-sort symbol<? (hash-keys active-table)))
  ;; Validate `requires:` and `conflicts:` over the closed active set.
  (for (fid active-ids)
    (using (feat (hash-ref active-table fid) :- feature-module)
      (for (req feat.requires)
        (cond
          ((hash-key? withdrawn-set req)
           (emit! 'required-feature-withdrawn fid req #f))
          ((not (hash-key? active-table req))
           (emit! 'missing-dependency fid req #f))))
      (for (conf feat.conflicts)
        (when (hash-key? active-table conf)
          (emit! 'feature-conflict fid conf #f)))))
  (if (pair? diagnostics)
    (make-feature-plan '() active-ids (list-sort symbol<? (hash-keys withdrawn-set)) (reverse diagnostics))
    (let-values (((order cycle-diags) (schedule-active-features active-ids active-table)))
      (make-feature-plan order active-ids (list-sort symbol<? (hash-keys withdrawn-set)) cycle-diags))))

(def (plan-ready? (plan : feature-plan)) => :boolean
  (null? plan.diagnostics))

(def (plan-active? (plan : feature-plan) (id : :symbol)) => :boolean
  (if (memq id plan.active) #t #f))

;;; Causal override check & Default-Closed Scope Composition (`Extension.lean`)

(def (call-with-scope-fence (candidate : object) (baseline : object) (action : :procedure))
  (instantiate-object! candidate)
  (parameterize ((active-object-constructions
                   (cons candidate (cons baseline (active-object-constructions)))))
    (action)))

(def (compute-causal-ancestors (features : :list))
  (def active-table (make-hash-table-eq))
  (for (feat features)
    (using (feat :- feature-module)
      (hash-put! active-table feat.id feat)))
  (def direct (make-hash-table-eq))
  (for (feat features)
    (using (feat :- feature-module)
      (hash-put! direct feat.id (feature-causal-deps feat active-table))))
  (def reachable (make-hash-table-eq))
  (def (visit id)
    (or (hash-get reachable id)
        (let (seen (make-hash-table-eq))
          (let walk ((queue (hash-ref direct id '())))
            (unless (null? queue)
              (let (dep (car queue))
                (if (hash-key? seen dep)
                  (walk (cdr queue))
                  (begin
                    (hash-put! seen dep #t)
                    (walk (append (hash-ref direct dep '()) (cdr queue))))))))
          (hash-put! reachable id seen)
          seen)))
  (for (feat features)
    (using (feat :- feature-module)
      (visit feat.id)))
  reachable)

(def (causally-comparable? reachable (a : :symbol) (b : :symbol)) => :boolean
  (or (eq? a b)
      (hash-key? (hash-ref reachable a) b)
      (hash-key? (hash-ref reachable b) a)))

(def (check-override-causality! (points : ExtensionPointTable) (features : :list)) => :void
  (def override-writers (make-hash-table-eq))
  (for (feat features)
    (using (feat :- feature-module)
      (def (record-writes contributions)
        (when (object? contributions)
          (for (slot (.all-slots contributions))
            (let (pt (hash-get points slot))
              (when (and pt (eq? (extension-point-policy pt) 'override))
                (hash-update! override-writers slot
                              (lambda (prev)
                                (if (memq feat.id prev) prev (cons feat.id prev)))
                              '()))))))
      (record-writes feat.extends)
      (record-writes feat.over)))
  (when (> (hash-length override-writers) 0)
    (let (reachable (compute-causal-ancestors features))
      (hash-for-each
        (lambda (slot writers)
          (let loop ((rest writers))
            (when (pair? rest)
              (let ((first (car rest)) (others (cdr rest)))
                (for (second others)
                  (unless (causally-comparable? reachable first second)
                    (raise-feature-error 'compose 'ambiguous-override-conflict
                                         "Concurrent incomparable features cannot both override the same slot"
                                         slot first second)))
                (loop others)))))
        override-writers))))

(def (apply-feature-slot-writes! (scope : object)
                                 (baseline : object)
                                 (points : ExtensionPointTable)
                                 (feature-id : :symbol)
                                 (verb : :symbol)
                                 writes)
  => object
  (if (not writes)
    scope
    (begin
      (unless (object? writes)
        (raise-feature-error 'compose 'policy-payload-mismatch
                             "Feature contribution map must be a POO object"
                             feature-id verb writes))
      (foldl
        (lambda (slot current)
          (def pt (hash-get points slot))
          (unless pt
            (raise-feature-error 'compose 'sealed-slot-override-forbidden
                                 "Feature cannot write sealed Core slot absent from extension-points:"
                                 feature-id slot))
          (using (pt :- extension-point)
            (check-verb-policy! pt verb feature-id)
            (unless (.slot? current slot)
              (raise-feature-error 'compose 'sealed-slot-override-forbidden
                                   "Core baseline is missing declared extension-point slot"
                                   feature-id slot))
            (let* ((pol (lookup-extension-policy pt.policy))
                   (next-val
                     (call-with-scope-fence current baseline
                       (lambda ()
                         (using (pol :- ExtensionPolicy)
                           (pol.combine slot pt.contract
                                        (.ref current slot)
                                        (.ref writes slot)
                                        pt.constant-fields))))))
              (.cc current slot next-val))))
        scope
        (.all-slots writes)))))

(def (compose (core-exports : object)
              (points : ExtensionPointTable)
              (ordered-features : :list))
  ;; Enforce causal comparability on `'override` writers before applying any write.
  (check-override-causality! points ordered-features)
  (def mounted (make-hash-table-eq))
  (def active-ids '())
  (let loop ((scope core-exports) (rest ordered-features) (contracts '()))
    (if (null? rest)
      (values (.cc scope '%active-features (reverse active-ids))
              (reverse contracts))
      (let (feat (car rest))
        (using (feat : feature-module)
          (set! active-ids (cons feat.id active-ids))
          (when feat.exports
            (unless (object? feat.exports)
              (raise-feature-error 'compose 'policy-payload-mismatch
                                   "Feature exports must be a POO object" feat.id feat.exports))
            (when (or (.slot? core-exports feat.id) (hash-key? mounted feat.id))
              (raise-feature-error 'compose 'feature-namespace-collision
                                   "Feature sub-object collides with existing Core or Feature slot"
                                   feat.id))
            (hash-put! mounted feat.id #t))
          (let* ((s1 (apply-feature-slot-writes! scope core-exports points feat.id 'extends feat.extends))
                 (s2 (apply-feature-slot-writes! s1 core-exports points feat.id 'over feat.over))
                 (s3 (if feat.exports (.cc s2 feat.id feat.exports) s2))
                 (next-contracts
                   (if feat.contract
                     (begin
                       (unless (and (object? feat.contract) (element? Type feat.contract))
                         (raise-feature-error 'compose 'invalid-feature-contract
                                              "Feature contract must be a POO Type" feat.id feat.contract))
                       (cons (cons feat.id feat.contract) contracts))
                     contracts)))
            (loop s3 (cdr rest) next-contracts)))))))

;;; Monotonic Composite Scope Contract

(define-type (FeatureScopeContract. @ Type. core-contract feature-contracts)
  .element?:
  (lambda (scope)
    (and (object? scope)
         (element? core-contract scope)
         (andmap (lambda (entry) (element? (cdr entry) scope)) feature-contracts)))
  .validate:
  (lambda (candidate)
    (unless (object? candidate)
      (raise-feature-error 'scope-contract 'contract-violation
                           "Composed scope must be a POO object" candidate))
    (def checked
      (call-with-scope-fence candidate candidate
        (lambda ()
          (with-catch
            (lambda (cause)
              (raise-feature-error 'scope-contract 'contract-violation
                                   "Core scope-contract rejected composed scope" cause))
            (lambda () (validate core-contract candidate))))))
    (for (entry feature-contracts)
      (let ((fid (car entry)) (fcontract (cdr entry)))
        (call-with-scope-fence checked checked
          (lambda ()
            (with-catch
              (lambda (cause)
                (raise-feature-error 'scope-contract 'contract-violation
                                     "Feature contract rejected composed scope" fid cause))
              (lambda () (validate fcontract checked)))
            (unless (element? fcontract checked)
              (raise-feature-error 'scope-contract 'contract-violation
                                   "Feature contract predicate failed on composed scope" fid))))))
    (unless (null? feature-contracts)
      (call-with-scope-fence checked checked
        (lambda ()
          (unless (element? core-contract checked)
            (raise-feature-error 'scope-contract 'contract-violation
                                 "Feature refinement violated Core scope-contract")))))
    checked))

(def (scope-contract (core-contract : object) (feature-contracts : :list)) => object
  (unless (element? Type core-contract)
    (raise-feature-error 'scope-contract 'invalid-extension-contract
                         "Core scope-contract must be a POO Type" core-contract))
  (if (null? feature-contracts)
    core-contract
    (.cc FeatureScopeContract.
         core-contract: core-contract
         feature-contracts: feature-contracts)))

;;; Pure active-feature predicates with Gerbil v0.19.1 `defspecializer`

(def (scope-active-flag? (scope : object) (flag : :symbol)) => :boolean
  (cond
    ((.slot? scope '%active-features)
     (let (flags (.ref scope '%active-features))
       (if (and (list? flags) (memq flag flags)) #t #f)))
    ((.slot? scope 'active-features)
     (let (flags (.ref scope 'active-features))
       (if (and (list? flags) (memq flag flags)) #t #f)))
    (else #f)))

(def {O} (active? (scope : O) (flag : :symbol)) => :boolean
  (and (object? scope) (scope-active-flag? scope flag)))

(defspecializer {T} (active?/object (scope : object) (flag : :symbol))
  for: active?
  => :boolean
  (scope-active-flag? scope flag))

(def {O} (module-active? (exports : O) (mod : :symbol) (flag : :symbol)) => :boolean
  (and (object? exports)
       (.slot? exports mod)
       (let (scope (.ref exports mod))
         (and (object? scope) (scope-active-flag? scope flag)))))

(defspecializer {T} (module-active?/object (exports : object) (mod : :symbol) (flag : :symbol))
  for: module-active?
  => :boolean
  (and (.slot? exports mod)
       (let (scope (.ref exports mod))
         (and (object? scope) (scope-active-flag? scope flag)))))
