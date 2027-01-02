;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/authoring`.
;;; Exposes concise `authoring.*` bindings via Gerbil's native `prefix-out`.
(import ./authoring/contracts)
(export (prefix-out (import: ./authoring/contracts) authoring.))
