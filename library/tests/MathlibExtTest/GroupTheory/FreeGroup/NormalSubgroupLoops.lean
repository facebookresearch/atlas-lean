/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.NormalSubgroupLoops
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! # Tests for reduced loops through right cosets in ranks one and two -/

namespace MathlibExtTest.NormalSubgroupLoops

open FreeGroup MulOpposite
open scoped Pointwise

/-- **A negative exponent modulo three.** In the free group on $a$, a reduced loop for the
subgroup $N=\langle a^3\rangle$ visits $Na^{-1}$. -/
public theorem inverseCoset_mod_cubes : let a := of ()
    let N := Subgroup.zpowers (a ^ 3)
    ∃ h ∈ N, ∃ i ≤ h.toWord.length,
      op (mk (h.toWord.take i)) • (N : Set (FreeGroup Unit)) =
        op a⁻¹ • (N : Set (FreeGroup Unit)) := by
  intro a N
  have comm : IsMulCommutative (FreeGroup Unit) :=
    isMulCommutative_iff_subsingleton.mpr inferInstance
  have normal : N.Normal := Subgroup.normal_of_isMulCommutative N
  apply exists_rightCoset_eq_prefix_of_normal
  exact Subgroup.zpowers_eq_bot.not.mpr fun he ↦ by simpa [a] using congrArg toWord he

/-- **The coset of a generator after imposing one relation.** For the normal closure $N$ of
$ab$ in the free group on $a,b$, a reduced loop for $N$ visits $Na$. -/
public theorem generatorCoset_mod_normalClosure : let a := of (0 : Fin 2)
    let b := of (1 : Fin 2)
    let N := Subgroup.normalClosure {a * b}
    ∃ h ∈ N, ∃ i ≤ h.toWord.length,
      QuotientGroup.rightRel N (mk (h.toWord.take i)) a := by
  intro a b N
  have hab : a * b ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hN : N ≠ ⊥ := by
    intro he
    have words := congrArg toWord ((N.eq_bot_iff_forall.mp he) _ hab)
    exact (by decide : (of (0 : Fin 2) * of 1).toWord ≠ []) words
  obtain ⟨h, hh, i, hi, hc⟩ := exists_rightCoset_eq_prefix_of_normal N hN a
  exact ⟨h, hh, i, hi, QuotientGroup.rightRel_apply.mpr ((rightCoset_eq_iff N).mp hc)⟩

end MathlibExtTest.NormalSubgroupLoops
