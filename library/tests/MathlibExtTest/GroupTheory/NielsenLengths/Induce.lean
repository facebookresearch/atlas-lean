/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Induce

/-!
# A positive rank and a fixed-point obstruction

The infinite cyclic group has abelianization of rank one. Inducing from
the subgroup of index one already gives an affine action without a common
fixed point.
-/

namespace MathlibExt.NielsenLengths

private theorem cyclic_rank (G : Type) [CommGroup G] (e : ℤ ≃+ Additive G) :
    Module.rank ℤ (Additive (Group.Abelianization G)) = 1 :=
  (e.trans Group.Abelianization.equivOfComm.toAdditive).toIntLinearEquiv.rank_eq.symm.trans
    (CommSemiring.rank_self ℤ)

example : ∃ χ : Multiplicative ℤ → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧ ∃ g, χ g = 1 := by
  apply character_of_rank
  rw [cyclic_rank (Multiplicative ℤ) (AddEquiv.refl ℤ)]
  exact zero_lt_one

example : ∃ (Ω : Type) (_ : Fintype Ω)
    (d : Displacement (Multiplicative ℤ) (EuclideanSpace ℝ Ω)),
    ∀ v, ∃ g, d.vec g + d.act g v ≠ v := by
  apply induce ⊤
  rw [cyclic_rank _ (Subgroup.topEquiv (G := Multiplicative ℤ)).symm.toAdditive]
  exact zero_lt_one

end MathlibExt.NielsenLengths
