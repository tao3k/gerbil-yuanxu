;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `utilities`.
;;; Exposes concise `util.*` bindings via Gerbil's native `prefix-out`.
(import ./utilities/algorithms
        ./utilities/functional
        ./utilities/final-projection-syntax
        ./utilities/runtime-receipt-syntax)
(export (prefix-out (import: ./utilities/algorithms) util.)
        (prefix-out (import: ./utilities/functional) util.)
        (prefix-out (import: ./utilities/final-projection-syntax) util.)
        (prefix-out (import: ./utilities/runtime-receipt-syntax) util.))
