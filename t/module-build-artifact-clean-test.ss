;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
(import (only-in :std/test test-suite check-equal? check-exception)
        (only-in :std/error Error?)
        (only-in :std/io/tempfile call-with-temporary-directory)
        (only-in :tao3k/yuanxu/observability/testing-case yuanxu-test-case)
        (only-in :tao3k/yuanxu/module-system/building/products
                 static-product-path clean-selected-outputs!))
(export module-build-artifact-clean-test)
(def (write-fixture path)
  (create-directory* (path-directory path))
  (call-with-output-file path (lambda (port) (display "keep" port))))
(def module-build-artifact-clean-test
  (test-suite "Selected runtime artifact cleanup"
    (yuanxu-test-case "partial runtime clean removes only the selected output family"
      (call-with-temporary-directory "selected-artifact-clean"
        (lambda (root)
          ;; .o1 is already gone: runtime clean left later generations behind.
          (def removed (append (map (cut path-expand <> root)
                                    '("core/owned.o2" "core/owned.o23" "core/owned~Old~0.o7"
                                      "core/owned.ssi" "core/owned.ssxi.ss" "core/owned.scm" "core/owned.c"))
                               (list (static-product-path 'core/owned root))))
          (def retained (append (map (cut path-expand <> root)
                                     '("core/owned-other.o2" "core/unselected.o2" "core/owned.ss"))
                                (list (static-product-path 'core/unselected root))))
          (for-each write-fixture (append removed retained))
          (clean-selected-outputs! '(core/owned) root)
          (for-each (lambda (path) (check-equal? (file-exists? path) #f)) removed)
          (for-each (lambda (path) (check-equal? (file-exists? path) #t)) retained)
          (clean-selected-outputs! '(core/owned core/missing/subunit) root)
          (check-equal? (file-exists? (path-expand "core/owned.ss" root)) #t))))
    (yuanxu-test-case "symlinked outputs are refused without touching their target"
      (call-with-temporary-directory "selected-artifact-symlink"
        (lambda (root)
          (def target (path-expand "target" root))
          (def link (path-expand "core/owned.o2" root))
          (write-fixture target)
          (create-directory* (path-directory link))
          (create-symbolic-link target link)
          (check-exception (clean-selected-outputs! '(core/owned) root) Error?)
          (check-equal? (call-with-input-file target read-line) "keep")
          (check-equal? (file-exists? link) #t))))))
