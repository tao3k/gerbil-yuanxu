;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `module-system/building`.
;;; Exposes concise `building.*` bindings via Gerbil's native `prefix-out`.
(import ./building/interface
        ./building/products
        ./building/source-package
        ./building/program-products)
(export (prefix-out (import: ./building/interface) building.)
        (prefix-out (import: ./building/products) building.)
        (prefix-out (import: ./building/source-package) building.)
        (prefix-out (import: ./building/program-products) building.))
