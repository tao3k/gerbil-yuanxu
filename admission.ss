;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `admission`.
;;; Exposes concise `admission.*` bindings via Gerbil's native `prefix-out`.
(import ./admission/contributions
        ./admission/publication
        ./admission/source)
(export (prefix-out (import: ./admission/contributions) admission.)
        (prefix-out (import: ./admission/publication) admission.)
        (prefix-out (import: ./admission/source) admission.))
