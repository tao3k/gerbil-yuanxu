#!/usr/bin/env -S gerbil interactive
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
;;; Copied into an isolated compiler Fixture's test-support directory.
(import :clan/poo/object
        (only-in :std/make make make-clean)
        (only-in "../init.ss" compiled-namespace-client.init.exports))

;; The test package owns its support spec at the init root even though this
;; entry lives in a subdirectory.
(def (main . args)
  (def tests (.get compiled-namespace-client.init.exports tests))
  (def spec (.get tests std-make-spec))
  (def srcdir (.get tests source-root))
  (match args
    (["spec"] (pretty-print spec))
    (["clean"] (make-clean spec srcdir: srcdir prefix: "compiled-namespace-client"))
    (else (make spec srcdir: srcdir prefix: "compiled-namespace-client"))))
