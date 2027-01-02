-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import Lake
open Lake DSL

package YuanxuProof where
  version := v!"0.1.0"

require LeanPoo from git
  "https://github.com/tao3k/lean-poo.git"
  @ "c6a1b43c4084c96365ace2533163a22be2c9a065"

@[default_target]
lean_lib YuanxuProof where
  roots := #[`YuanxuProof]
