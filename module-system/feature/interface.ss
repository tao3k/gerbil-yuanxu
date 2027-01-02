;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;;
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Boundary: public POO interface of the Module System Feature kernel.
;;; Invariant: implementation ownership remains in the live orthogonal kernel modules.
;;; Typed Plane A extensions & MOP protocols live on sibling facade `module-system/feature.ss` (`feature.*`).
(import :tao3k/yuanxu/module-system/feature/model
        :tao3k/yuanxu/module-system/feature/resolver
        :tao3k/yuanxu/module-system/feature/feature-manifest
        :tao3k/yuanxu/module-system/feature/composition
        :tao3k/yuanxu/module-system/feature/syntax)

(export (import: :tao3k/yuanxu/module-system/feature/model)
        (import: :tao3k/yuanxu/module-system/feature/resolver)
        (import: :tao3k/yuanxu/module-system/feature/feature-manifest)
        (import: :tao3k/yuanxu/module-system/feature/composition)
        (import: :tao3k/yuanxu/module-system/feature/syntax))
