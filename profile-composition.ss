;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Plane A static code facade for `profile-composition`.
;;; Exposes concise `profile.*` bindings via Gerbil's native `prefix-out`.
(import ./profile-composition/bindings
        ./profile-composition/profile-bundle
        ./profile-composition/user-profile
        ./profile-composition/gate
        ./profile-composition/policy)
(export (prefix-out (import: ./profile-composition/bindings) profile.)
        (prefix-out (import: ./profile-composition/profile-bundle) profile.)
        (prefix-out (import: ./profile-composition/user-profile) profile.)
        (prefix-out (import: ./profile-composition/gate) profile.)
        (prefix-out (import: ./profile-composition/policy) profile.))
