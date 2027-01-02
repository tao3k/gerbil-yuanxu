;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/feature`.
;;; Exposes concise `feature.*` bindings via Gerbil's native `prefix-out`.
;;; Never imports `./feature/interface.ss` (Plane B cold manifest).
(import ./feature/extension
        ./feature/protocol
        ./feature/family
        ./feature/suite
        ./feature/plan)
(export (prefix-out (import: ./feature/extension) feature.)
        (prefix-out (import: ./feature/protocol) feature.)
        (prefix-out (import: ./feature/family) feature.)
        (prefix-out (import: ./feature/suite) feature.)
        (prefix-out (import: ./feature/plan) feature.))
