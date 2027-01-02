;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/observability`.
;;; Exposes concise `observability.*` bindings via Gerbil's native `prefix-out`.
(import ./observability/diagnostics
        ./observability/presentation)
(export (prefix-out (import: ./observability/diagnostics) observability.)
        (prefix-out (import: ./observability/presentation) observability.))
