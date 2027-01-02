;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `graph`.
;;; Exposes concise `graph.*` bindings via Gerbil's native `prefix-out`.
;;; Never imports `./graph/interface.ss`.
(import ./graph/algorithms
        ./graph/contribution
        ./graph/payload-operations
        ./graph/operation
        ./graph/apply)
(export (prefix-out (import: ./graph/algorithms) graph.)
        (prefix-out (import: ./graph/contribution) graph.)
        (prefix-out (import: ./graph/payload-operations) graph.)
        (prefix-out (import: ./graph/operation) graph.)
        (prefix-out (import: ./graph/apply) graph.))
