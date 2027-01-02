/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SylowNormalizerAbnormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Tests for abnormality of Sylow normalizers -/

open DihedralGroup Subgroup

-- A rotation of the triangle moves the reflection subgroup. The rotation belongs to the
-- join of the two normalizers but not to the first normalizer alone.
example :
    let H := normalizer (zpowers (sr 0 : DihedralGroup 3) : Set (DihedralGroup 3))
    r 1 ∉ H ∧ r 1 ∈ H ⊔ H.map (MulAut.conj (r 1)).toMonoidHom := by
  let P : Sylow 2 (DihedralGroup 3) := Sylow.ofCard (zpowers (sr 0)) (by
    rw [Nat.card_zpowers, orderOf_sr, DihedralGroup.nat_card,
      Nat.factorization_mul_apply_of_coprime (by decide), Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero, pow_one])
  refine ⟨fun h => ?_, P.mem_sup_normalizer (r 1)⟩
  have hmem := (mem_normalizer_iff.mp h (sr 0)).mp (mem_zpowers _)
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_sr] at hmem
  exact absurd hmem (by decide)

-- The prime need not divide the group order. Use the pointwise action for the conjugate.
open scoped Pointwise in
example (P : Sylow 2 (Multiplicative (ZMod 3))) (g : Multiplicative (ZMod 3)) :
    g ∈ normalizer P ⊔ MulAut.conj g • normalizer P :=
  P.mem_sup_normalizer g
