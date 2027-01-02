;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/convergence`.
;;; Exposes concise `convergence.*` bindings via Gerbil's native `prefix-out`.
(import ./convergence/types
        ./convergence/combiners
        ./convergence/resolver
        ./convergence/bridge)
(export (prefix-out (import: ./convergence/types) convergence.)
        (prefix-out (import: ./convergence/combiners) convergence.)
        (prefix-out (import: ./convergence/resolver) convergence.)
        (prefix-out (import: ./convergence/bridge) convergence.))
