;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `ops`.
;;; Exposes concise `ops.*` bindings via Gerbil's native `prefix-out`.
;;; Never imports `./ops/interface.ss`.
(import ./ops/config
        ./ops/types
        ./ops/progress
        ./ops/func
        ./ops/objects
        ./ops/selected-package-writer)
(export (prefix-out (import: ./ops/config) ops.)
        (prefix-out (import: ./ops/types) ops.)
        (prefix-out (import: ./ops/progress) ops.)
        (prefix-out (import: ./ops/func) ops.)
        (prefix-out (import: ./ops/objects) ops.)
        (prefix-out (import: ./ops/selected-package-writer) ops.))
