;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/testing`.
;;; Exposes concise `testing.*` bindings via Gerbil's native `prefix-out`.
(import ./testing/projection)
(export (prefix-out (import: ./testing/projection) testing.))
