;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `types`.
;;; Exposes concise `types.*` bindings via Gerbil's native `prefix-out`.
(import ./types/contracts
        ./types/facts
        ./types/ports)
(export (prefix-out (import: ./types/contracts) types.)
        (prefix-out (import: ./types/facts) types.)
        (prefix-out (import: ./types/ports) types.))
