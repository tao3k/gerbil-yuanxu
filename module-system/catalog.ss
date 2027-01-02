;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/catalog`.
;;; Exposes concise `catalog.*` bindings via Gerbil's native `prefix-out`.
(import ./catalog/objects
        ./catalog/metadata
        ./catalog/values)
(export (prefix-out (import: ./catalog/objects) catalog.)
        (prefix-out (import: ./catalog/metadata) catalog.)
        (prefix-out (import: ./catalog/values) catalog.))
