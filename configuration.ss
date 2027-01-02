;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `configuration`.
;;; Exposes concise `config.*` bindings via Gerbil's native `prefix-out`.
(import ./configuration/diagnostics
        ./configuration/json
        ./configuration/slot-origin)
(export (prefix-out (import: ./configuration/diagnostics) config.)
        (prefix-out (import: ./configuration/json) config.)
        (prefix-out (import: ./configuration/slot-origin) config.))
