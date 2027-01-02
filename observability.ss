;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `observability`.
;;; Exposes concise `obs.*` bindings via Gerbil's native `prefix-out`.
(import ./observability/types
        (only-in ./observability/funcs
                 yuanxu-observation-admission-facts
                 yuanxu-observation-admission-explanation
                 yuanxu-observation-admission-summary
                 yuanxu-observation-summary-sexp
                 yuanxu-debug-allocation-current?)
        ./observability/objects
        ./observability/slot-presentation
        ./observability/debug
        ./observability/output
        ./observability/testing-case
        ./observability/testing-fixture
        ./observability/testing-script
        ./observability/testing-source
        ./observability/testing-observation
        ./observability/testing-retention)
(export (prefix-out (import: ./observability/types) obs.)
        (prefix-out yuanxu-observation-admission-facts obs.)
        (prefix-out yuanxu-observation-admission-explanation obs.)
        (prefix-out yuanxu-observation-admission-summary obs.)
        (prefix-out yuanxu-observation-summary-sexp obs.)
        (prefix-out yuanxu-debug-allocation-current? obs.)
        (prefix-out (import: ./observability/objects) obs.)
        (prefix-out (import: ./observability/slot-presentation) obs.)
        (prefix-out (import: ./observability/debug) obs.)
        (prefix-out (import: ./observability/output) obs.)
        (prefix-out (import: ./observability/testing-case) obs.)
        (prefix-out (import: ./observability/testing-fixture) obs.)
        (prefix-out (import: ./observability/testing-script) obs.)
        (prefix-out (import: ./observability/testing-source) obs.)
        (prefix-out (import: ./observability/testing-observation) obs.)
        (prefix-out (import: ./observability/testing-retention) obs.))
