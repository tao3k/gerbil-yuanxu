;;; -*- Gerbil -*-
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
;;; Pure Gerbil Scheme fixture generator for the 1000-module downstream/package gates.
(import (only-in :std/source this-source-file)
        (only-in :std/misc/ports read-all-as-string))
(export generate-thousand-package-fixture)

(def (write-text path text (executable? #f))
  (create-directory* (path-directory path))
  (call-with-output-file (if executable?
                           (list path: path permissions: #o755 truncate: #t)
                           (list path: path truncate: #t))
    (lambda (port) (display text port))))

(def (replace-once text old replacement)
  (let (idx (string-contains text old))
    (if idx
      (string-append (substring text 0 idx)
                     replacement
                     (substring text (+ idx (string-length old)) (string-length text)))
      text)))

(def (copy-directory-files src dst)
  (create-directory* dst)
  (for-each
    (lambda (name)
      (let ((from (path-expand name src))
            (to (path-expand name dst)))
        (case (file-info-type (file-info from))
          ((directory) (copy-directory-files from to))
          ((regular) (write-text to (call-with-input-file from read-all-as-string))))))
    (directory-files (list path: src ignore-hidden: 'dot-and-dot-dot))))

(def (scheme-string-literal text)
  (call-with-output-string (lambda (port) (write text port))))

(def (generate-thousand-package-fixture (root : :string) profile?: (profile? : :boolean := #f))
  (when (file-exists? root)
    (error "thousand-package fixture root already exists" root))
  (create-directory* root)
  (def producer (path-expand "producer" root))
  (def templates-parent (path-directory (this-source-file)))
  (def templates (path-expand "thousand-consumer" templates-parent))

  (write-text (path-expand "gerbil.pkg" producer)
    "(package: yuanxu-thousand-library prelude: :tao3k/yuanxu/prelude)\n")
  (write-text (path-expand "build.ss" producer)
    "#!/usr/bin/env gxi\n(import :std/build-script)\n(defbuild-script '())\n"
    #t)
  (write-text (path-expand ".gitignore" producer) "manifest.ss\n")

  (def module-clauses
    (let loop ((n 0) (acc '()))
      (if (< n 1000)
        (loop (+ n 1) (cons (string-append "(module-" (number->string n) ")") acc))
        (string-join (reverse acc) " "))))
  (write-text (path-expand "init.ss" producer)
    (string-append "(yuanxu! :test-dir \"./t\" source: \"./modules\" mode: explicit "
                   module-clauses ")\n"))

  (def types-body
    (string-append
      "(import (only-in :clan/poo/type Type.)\n"
      "  (only-in :clan/poo/object object?))\n"
      "(def ScopeContract (.cc Type. identity: 'thousand/scope .element?: object?))\n"
      "(export ScopeContract)\n"))
  (def selected-objects-body
    (string-append
      "(import (only-in :clan/poo/object .def .get with-slot-dependencies))\n"
      "(def evaluations 0)\n"
      "(.def (Scope. scope [] config)\n"
      "  plan: (with-slot-dependencies scope\n"
      "          (lambda () (set! evaluations (1+ evaluations)) (list (.get config port))))\n"
      "  computations: (lambda () evaluations)\n"
      "  unselected: (error \"unselected business value forced\"))\n"
      "(export Scope.)\n"))
  (def unselected-objects-body
    (replace-once selected-objects-body
      "(def evaluations 0)"
      "(def evaluations (error \"unselected Objects initializer ran\"))"))
  (def provider-import
    (string-append
      "(import (rename-in (only-in \"../module-0/types.ss\" ScopeContract)\n"
      "                   (ScopeContract ProviderScopeContract)))\n"))

  (let loop ((number 0))
    (when (< number 1000)
      (let* ((id (string-append "module-" (number->string number)))
             (owner (path-expand (string-append "modules/" id) producer))
             (selected? (<= number 1)))
        (write-text (path-expand "types.ss" owner) types-body)
        (write-text (path-expand "objects.ss" owner)
          (if selected? selected-objects-body unselected-objects-body))
        (write-text (path-expand "config.ss" owner)
          (if selected?
            "(def Config (.o port: 5432))\n"
            "(def Config (error \"unselected Config initializer ran\"))\n"))
        (write-text (path-expand "interface.ss" owner)
          (string-append
            (if (= number 0) "" provider-import)
            "(.def Module identity: '" id
            (if (= number 1) " tags: '(security)" " tags: '(other)") "\n"
            "  core: (.o scope-contract: ScopeContract\n"
            "    exports: (.o (:: @ Scope.) config: Config))\n"
            "  features: (.o unused: (error \"unselected Feature forced\")))\n"))
        (cond
          ((= number 0)
           (write-text (path-expand "build.ss" owner)
             "(.def Build\n  defbuild-script:\n  (.o spec: '(\"types\" \"objects\" \"config\" \"interface\")))\n"))
          ((= number 1)
           (write-text (path-expand "build.ss" owner)
             "(.def Build\n  defbuild-script:\n  (.o spec: '((gxc: \"support\" \"-cc-options\" \"-DYUANXU_THOUSAND_OWNER=1\"))))\n")
           (write-text (path-expand "support.ss" owner)
             (string-append
               "(begin-foreign\n"
               "  (c-declare \"#ifndef YUANXU_THOUSAND_OWNER\\n#error selected owner compiler option missing\\n#endif\"))\n"
               "(def owner-support 1)\n"
               "(export owner-support)\n")))
          (else
           (write-text (path-expand "build.ss" owner)
             "(def Build (error \"unselected Build initializer ran\"))\n"))))
      (loop (+ number 1))))

  (def consumer (path-expand "consumer" root))
  (for-each
    (lambda (name)
      (let ((from (path-expand name templates)))
        (when (and (eq? (file-info-type (file-info from)) 'regular)
                   (not (equal? name "scope-control.ss")))
          (let* ((raw (call-with-input-file from read-all-as-string))
                 (text (if (and profile? (equal? name "use.ss"))
                         (replace-once raw "'(module-0 module-1)" "'(module-1)")
                         raw)))
            (write-text (path-expand name consumer) text (equal? name "build.ss"))))))
    (directory-files (list path: templates ignore-hidden: 'dot-and-dot-dot)))

  (def window (scheme-string-literal (path-expand "modules" producer)))
  (def selection
    (if profile?
      "mode: auto mount: Corpus profile: security"
      "mode: explicit mount: Corpus (module-0) (module-1)"))
  (write-text (path-expand "init.ss" consumer)
    (string-append "(yuanxu! :load-modules " window " :test-dir \"./t\" " selection ")\n"))

  (def control (path-expand "scope-control" root))
  (write-text (path-expand "gerbil.pkg" control)
    "(package: yuanxu-thousand-scope-control prelude: :tao3k/yuanxu/prelude)\n")
  (write-text (path-expand "init.ss" control)
    (string-append "(yuanxu! :load-modules " window
                   " :test-dir \"./t\" mode: explicit mount: Corpus (module-0) (module-1) (module-2))\n"))
  (write-text (path-expand "use.ss" control)
    (call-with-input-file (path-expand "scope-control.ss" templates) read-all-as-string))

  (def missing (path-expand "missing-provider" root))
  (for-each
    (lambda (name)
      (unless (equal? name "init.ss")
        (let ((from (path-expand name consumer)))
          (when (eq? (file-info-type (file-info from)) 'regular)
            (write-text (path-expand name missing)
              (call-with-input-file from read-all-as-string)
              (equal? name "build.ss"))))))
    (directory-files (list path: consumer ignore-hidden: 'dot-and-dot-dot)))
  (write-text (path-expand "init.ss" missing)
    (string-append "(yuanxu! :load-modules " window
                   " :test-dir \"./t\" mode: explicit mount: Corpus (module-1))\n"))

  (def pkg-consumer (path-expand "package-consumer" root))
  (copy-directory-files (path-expand "package-consumer" templates-parent) pkg-consumer)
  (write-text (path-expand "build.ss" pkg-consumer)
    (call-with-input-file (path-expand "build.ss" templates) read-all-as-string)
    #t)
  root)
