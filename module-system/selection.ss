;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/selection`.
;;; Exposes concise `selection.*` bindings via Gerbil's native `prefix-out`.
(import ./selection/flags
        ./selection/objects
        ./selection/contract
        ./selection/syntax
        ./selection/init-syntax)
(export (prefix-out (import: ./selection/flags) selection.)
        (prefix-out (import: ./selection/objects) selection.)
        (prefix-out (import: ./selection/contract) selection.)
        (prefix-out (import: ./selection/syntax) selection.)
        (prefix-out (import: ./selection/init-syntax) selection.))
