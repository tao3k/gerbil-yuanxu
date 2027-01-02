;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `object`.
;;; Exposes concise `obj.*` bindings via Gerbil's native `prefix-out`.
;;; Never imports `./object/interface.ss`.
(import ./object/funcs
        ./object/indexed
        ./object/role-syntax
        ./object/syntax)
(export (prefix-out (import: ./object/funcs) obj.)
        (prefix-out (import: ./object/indexed) obj.)
        (prefix-out (import: ./object/role-syntax) obj.)
        (prefix-out (import: ./object/syntax) obj.))
