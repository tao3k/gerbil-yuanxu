;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/epoch`.
;;; Exposes concise `epoch.*` bindings via Gerbil's native `prefix-out`.
(import ./epoch/types
        ./epoch/objects
        ./epoch/cache
        ./epoch/scanner)
(export (prefix-out (import: ./epoch/types) epoch.)
        (prefix-out (import: ./epoch/objects) epoch.)
        (prefix-out (import: ./epoch/cache) epoch.)
        (prefix-out (import: ./epoch/scanner) epoch.))
