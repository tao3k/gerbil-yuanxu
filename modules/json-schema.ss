;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `modules/json-schema`.
;;; Never imports `./json-schema/interface.ss` (Plane B cold manifest).
(import ./json-schema/types
        ./json-schema/contracts
        ./json-schema/func
        ./json-schema/objects)
(export (prefix-out (import: ./json-schema/types) json-schema.)
        (prefix-out (import: ./json-schema/contracts) json-schema.)
        (prefix-out (import: ./json-schema/func) json-schema.)
        (prefix-out (import: ./json-schema/objects) json-schema.))
