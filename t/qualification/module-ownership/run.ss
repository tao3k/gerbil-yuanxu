;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Runtime source controls using the installed std/test harness.
(import :std/test/base
        (only-in "../../composition-roles-test.ss" composition-roles-test)
        (only-in "../../feature-composition-test.ss" feature-composition-test)
        (only-in "../../feature-manifest-test.ss" feature-manifest-test)
        (only-in "../../feature-sealed-scope-bridge-test.ss" feature-sealed-scope-bridge-test)
        (only-in "../../feature-structural-contracts-test.ss" feature-structural-contracts-test)
        (only-in "../../feature-syntax-test.ss" feature-syntax-test)
        (only-in "../../feature-test.ss" feature-test)
        (only-in "../../utilities-functional-test.ss" utilities-functional-test)
        (only-in "../../path-slots-test.ss" path-slots-test))

;; Export the existing std/test suites. Gerbil owns their lifecycle and verdict.
(export composition-roles-test
        feature-composition-test
        feature-manifest-test
        feature-sealed-scope-bridge-test
        feature-structural-contracts-test
        feature-syntax-test
        feature-test
        utilities-functional-test
        path-slots-test)
