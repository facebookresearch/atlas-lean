/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42

/-!
# Checks for `F_q`-groups, `F*`-groups and radicable parts
-/

open MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42Wanted

/-- A finite group is an `F*`-group. -/
example (U : Type*) [Group U] [Finite U] : IsFStar U :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨1, Set.toFinite _⟩

/-- A finite group has a radicable part, the trivial subgroup. So a counterexample is infinite. -/
example (U : Type*) [Group U] [Finite U] : HasRadicablePart U :=
  ⟨⊥, inferInstance, by simp, fun x hx _ _ =>
    ⟨1, one_mem _, (one_pow _).trans (Subgroup.mem_bot.1 hx).symm⟩⟩

/-- The condition on `F_q`-groups is not automatic. In the infinite dihedral group the reflection
`sr 0` and any conjugate of the reflection `sr 1` generate an infinite subgroup. -/
example : ¬ IsFq 2 (DihedralGroup 0) := by
  intro h
  let N := Subgroup.normalizer ((⊥ : Subgroup (DihedralGroup 0)) : Set (DihedralGroup 0))
  have hN : ∀ x, x ∈ N := fun x => (Subgroup.normalizer_eq_top ⊥).ge (Subgroup.mem_top x)
  -- the quotient by the trivial subgroup is the group itself
  have hmk : ∀ x : N, (QuotientGroup.mk x : NormalizerQuotient (⊥ : Subgroup (DihedralGroup 0))) =
      1 → (x : DihedralGroup 0) = 1 := fun x hx => (QuotientGroup.eq_one_iff x).1 hx
  let s : ZMod 0 → N := fun i => ⟨.sr i, hN _⟩
  have hord : ∀ i, orderOf (QuotientGroup.mk (s i) :
      NormalizerQuotient (⊥ : Subgroup (DihedralGroup 0))) = 2 := by
    intro i
    refine orderOf_eq_prime (congrArg QuotientGroup.mk (a₁ := s i ^ 2) (a₂ := 1)
      (Subtype.ext ((pow_two _).trans (DihedralGroup.sr_mul_self i)))) fun e => ?_
    cases (hmk _ e).trans DihedralGroup.one_def
  obtain ⟨c, hc⟩ := h ⊥ (Set.finite_singleton 1) _ _ (hord 0) (hord 1)
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (finite_zpowers.1 (hc.subset
    (Subgroup.zpowers_le.2 (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))).to_subtype)
  have h2 : (.sr 0 * ((c : DihedralGroup 0)⁻¹ * .sr 1 * c) : DihedralGroup 0) ^ n = 1 :=
    hmk ((s 0 * (c⁻¹ * s 1 * c)) ^ n) h1
  -- the product of the two reflections is a rotation by an odd number of steps
  have hrot : ∀ i : ZMod 0, (DihedralGroup.r (1 + 2 * i)) ^ n ≠ 1 := by
    intro i hi
    rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at hi
    have key : ∀ j : ℤ, (1 + 2 * j) * (n : ℤ) ≠ 0 := by
      intro j hj
      rcases mul_eq_zero.1 hj with h | h <;> omega
    exact key i hi
  generalize (c : DihedralGroup 0) = d at h2
  rcases d with i | i
  · refine hrot i (Eq.trans ?_ h2)
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr]
    congr 2
    ring
  · refine hrot (i - 1) (Eq.trans ?_ h2)
    rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr]
    congr 2
    ring

/-- There is an `F*`-group with the minimal condition for subgroups and no radicable part. -/
example : ∃ (U : Type) (_ : Group U), IsFStar U ∧ WellFoundedLT (Subgroup U) ∧
    ¬ HasRadicablePart U := by
  have h := fStarMinimalHasRadicablePart_refuted
  simp only [fStarMinimalHasRadicablePart, not_forall] at h
  obtain ⟨U, _, hF, hW, hU⟩ := h
  exact ⟨U, _, hF, hW, hU⟩
