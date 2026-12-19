/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EliasOmega

open MathlibExt.InformationTheory.EliasOmega

-- The smallest positive input takes only the terminator. The low bits of a longer input
-- follow the previously encoded length, rather than preceding it.
example : encode 1 = [false] := by decide +kernel

example : encode 19 = [true, false, true, false, false, true, false, false, true, true, false] := by
  decide +kernel

example (n : ℕ+) (h : n ≠ 1) : ¬encode 1 <+: encode n := prefixFree h.symm
