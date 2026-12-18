/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NarrowDNFConstantRestriction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {n m : ℕ} (S : Fin m → Finset (Fin n)) (z : Fin m → Fin n → Bool)
    (width : ∀ i, (S i).card ≤ 2) :=
  narrow_dnf_constant_restriction (by decide : 0 < 2) S z width (1/8) (by constructor <;> norm_num)
