;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/schema`.
;;; Exposes concise `schema.*` bindings via Gerbil's native `prefix-out`.
;;; Never imports `./schema/interface.ss`.
(import ./schema/slot-contracts
        ./schema/relations
        ./schema/validation)
(export (prefix-out (import: ./schema/slot-contracts) schema.)
        (prefix-out (import: ./schema/relations) schema.)
        (prefix-out (import: ./schema/validation) schema.))
