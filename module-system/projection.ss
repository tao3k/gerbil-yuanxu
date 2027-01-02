;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/projection`.
;;; Exposes concise `projection.*` bindings via Gerbil's native `prefix-out`.
(import ./projection/option-objects
        ./projection/option-validation)
(export (prefix-out (import: ./projection/option-objects) projection.)
        (prefix-out (import: ./projection/option-validation) projection.))
