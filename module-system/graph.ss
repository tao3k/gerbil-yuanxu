;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/graph`.
;;; Exposes concise `graph.*` bindings via Gerbil's native `prefix-out`.
(import ./graph/funs
        ./graph/build-closure)
(export (prefix-out (import: ./graph/funs) graph.)
        (prefix-out (import: ./graph/build-closure) graph.))
