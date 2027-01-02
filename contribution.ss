;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `contribution`.
;;; Exposes concise `contribution.*` bindings via Gerbil's native `prefix-out`.
(import ./contribution/objects
        ./contribution/verification)
(export (prefix-out (import: ./contribution/objects) contribution.)
        (prefix-out (import: ./contribution/verification) contribution.))
