/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicExtensions

/-! Examples and checks for `MathlibExt.GroupTheory.CyclicExtensions`. -/

namespace MathlibExtTest.GroupTheory.CyclicExtensions

/-- The trivial subgroup of $\mathbb Z$ is a base group. -/
private theorem bot_isBaseGroup : (⊥ : Subgroup (Multiplicative ℤ)).IsBaseGroup :=
  (Subgroup.isBaseGroup_iff ⊥).mpr ⟨inferInstance, ⟨QuotientGroup.quotientBot⟩⟩

/-- $\mathbb Z$ maps onto itself, so it is $\ast$-by-$\mathbb Z$. -/
example : IsStarByZ (Multiplicative ℤ) :=
  isStarByZ_iff.mpr ⟨MonoidHom.id _, Function.surjective_id⟩

/-- $\mathbb Z$ is finite-by-$\mathbb Z$ and abelian-by-$\mathbb Z$, with the trivial base
group. -/
example : IsFiniteByZ (Multiplicative ℤ) ∧ IsAbelianByZ (Multiplicative ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [isFiniteByZ_iff]
    exact ⟨⊥, bot_isBaseGroup, inferInstance⟩
  · rw [isAbelianByZ_iff]
    refine ⟨⊥, bot_isBaseGroup, IsMulCommutative.of_comm fun a b => ?_⟩
    rw [Subsingleton.elim a 1, one_mul, mul_one]

/-- The trivial group does not map onto $\mathbb Z$, so it is not $\ast$-by-$\mathbb Z$. -/
example : ¬ IsStarByZ Unit := by
  rw [isStarByZ_iff]
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
  rw [Subsingleton.elim x 1, map_one] at hx
  exact absurd (congrArg Multiplicative.toAdd hx) (by decide)

end MathlibExtTest.GroupTheory.CyclicExtensions
