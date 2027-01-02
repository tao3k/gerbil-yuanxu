;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/loader`.
;;; Exposes concise `loader.*` bindings via Gerbil's native `prefix-out`.
(import ./loader/objects
        ./loader/load-path)
(export (prefix-out (import: ./loader/objects) loader.)
        (prefix-out (import: ./loader/load-path) loader.))
