;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/units`.
;;; Exposes concise `units.*` bindings via Gerbil's native `prefix-out`.
(import ./units/types
        ./units/func
        ./units/objects)
(export (prefix-out (import: ./units/types) units.)
        (prefix-out (import: ./units/func) units.)
        (prefix-out (import: ./units/objects) units.))
