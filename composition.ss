;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `composition`.
;;; Exposes concise `composition.*` bindings via Gerbil's native `prefix-out`.
(import ./composition/lineage
        ./composition/roles)
(export (prefix-out (import: ./composition/lineage) composition.)
        (prefix-out (import: ./composition/roles) composition.))
