/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

/-!
# Support functions of menus

* `menuSupportFunctions_mixture_union_singleton_ball`
-/

@[expose] public section

namespace MathlibExt.Economics.MenuSupportFunctionsWanted

/-- The probability simplex on a finite outcome space. -/
def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

/-- The lottery assigning equal weight to every outcome. -/
noncomputable def uniformLottery (Z : Type*) [Fintype Z] : Z → ℝ :=
  fun _ => 1 / (Fintype.card Z : ℝ)

/-- The unit Euclidean sphere in the subspace of zero-sum utilities. -/
def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

/-- The supremum of expected utility over a menu. -/
noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

/-- The set of pairwise mixtures of lotteries from two menus. -/
def menuMixture (Z : Type*) (A B : Set (Z → ℝ)) (lam : ℝ) : Set (Z → ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = fun z => lam * a z + (1 - lam) * b z}

section Helpers

variable {Z : Type*} [Fintype Z]

private theorem support_eq_of_max {A : Set (Z → ℝ)} {u p : Z → ℝ} (hp : p ∈ A)
    (hmax : ∀ q ∈ A, (∑ z, u z * q z) ≤ ∑ z, u z * p z) :
    supportFunction Z A u = ∑ z, u z * p z := by
  have hmem : (∑ z, u z * p z) ∈ (fun q => ∑ z, u z * q z) '' A := ⟨p, hp, rfl⟩
  have hbound : ∀ x ∈ (fun q => ∑ z, u z * q z) '' A, x ≤ ∑ z, u z * p z := by
    rintro _ ⟨q, hq, rfl⟩
    exact hmax q hq
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

private theorem exists_menu_max {A : Set (Z → ℝ)} (hne : A.Nonempty) (hclosed : IsClosed A)
    (hsub : A ⊆ lotterySimplex Z) (u : Z → ℝ) :
    ∃ p ∈ A, ∀ q ∈ A, (∑ z, u z * q z) ≤ ∑ z, u z * p z := by
  have hbox : A ⊆ Set.Icc (0 : Z → ℝ) 1 := by
    intro p hp
    have hp' := hsub hp
    refine ⟨hp'.1, fun z => ?_⟩
    have hle : p z ≤ ∑ w, p w :=
      Finset.single_le_sum (fun w _ => hp'.1 w) (Finset.mem_univ z)
    simpa only [hp'.2, Pi.one_apply] using hle
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hbox
  exact hcompact.exists_isMaxOn hne (f := fun p => ∑ z, u z * p z) (by fun_prop)

private theorem dot_le_dot_add_dist {p : Z → ℝ} (hp : p ∈ lotterySimplex Z)
    (u v : Z → ℝ) :
    (∑ z, u z * p z) ≤ (∑ z, v z * p z) + dist u v := by
  calc
    (∑ z, u z * p z) ≤ ∑ z, (v z + dist u v) * p z := by
      apply Finset.sum_le_sum
      intro z _
      have hz : u z - v z ≤ dist u v :=
        (le_abs_self _).trans (by simpa only [Real.dist_eq] using dist_le_pi_dist u v z)
      exact mul_le_mul_of_nonneg_right (by linarith) (hp.1 z)
    _ = (∑ z, v z * p z) + dist u v := by
      rw [show (∑ z, (v z + dist u v) * p z) =
        ∑ z, (v z * p z + dist u v * p z) by simp only [add_mul]]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one]

private theorem continuous_support {A : Set (Z → ℝ)} (hne : A.Nonempty)
    (hclosed : IsClosed A) (hsub : A ⊆ lotterySimplex Z) :
    Continuous (supportFunction Z A) := by
  have hle (u v : Z → ℝ) : supportFunction Z A u ≤ supportFunction Z A v + dist u v := by
    obtain ⟨p, hp, hpmax⟩ := exists_menu_max hne hclosed hsub u
    obtain ⟨q, hq, hqmax⟩ := exists_menu_max hne hclosed hsub v
    rw [support_eq_of_max hp hpmax, support_eq_of_max hq hqmax]
    exact (dot_le_dot_add_dist (hsub hp) u v).trans (add_le_add (hqmax p hp) le_rfl)
  rw [Metric.continuous_iff]
  intro u eps heps
  refine ⟨eps, heps, fun v hv => lt_of_le_of_lt ?_ hv⟩
  rw [Real.dist_eq, abs_le]
  have huv := hle u v
  have hvu := hle v u
  rw [dist_comm u v] at huv
  constructor <;> linarith

private theorem support_singleton (u p : Z → ℝ) :
    supportFunction Z {p} u = ∑ z, u z * p z := by
  simp [supportFunction]

private theorem dot_uniform {u : Z → ℝ} (hu : u ∈ tangentSphere Z) :
    (∑ z, u z * uniformLottery Z z) = 0 := by
  simp only [uniformLottery, ← Finset.sum_mul, hu.1, zero_mul]

private theorem support_ball (hcard : 2 ≤ Fintype.card Z) {u : Z → ℝ}
    (hu : u ∈ tangentSphere Z) (eps : ℝ) (heps : 0 ≤ eps)
    (hsmall : eps ≤ 1 / (Fintype.card Z : ℝ)) :
    supportFunction Z {p ∈ lotterySimplex Z |
      Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps := by
  let p : Z → ℝ := fun z => uniformLottery Z z + eps * u z
  have hcard_ne : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast (by omega :
    Fintype.card Z ≠ 0)
  have hup : ∀ z, -1 ≤ u z := by
    intro z
    have hz : u z ^ 2 ≤ ∑ w, u w ^ 2 :=
      Finset.single_le_sum (fun w _ => sq_nonneg (u w)) (Finset.mem_univ z)
    rw [hu.2] at hz
    nlinarith
  have hps : p ∈ lotterySimplex Z := by
    refine ⟨fun z => ?_, ?_⟩
    · have hz := mul_le_mul_of_nonneg_left (hup z) heps
      dsimp [p, uniformLottery]
      linarith
    · change (∑ z, (uniformLottery Z z + eps * u z)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu.1, mul_zero, add_zero]
      simp [uniformLottery, hcard_ne]
  have hnorm : (∑ z, (p z - uniformLottery Z z) ^ 2) = eps ^ 2 := by
    simp only [p, add_sub_cancel_left, mul_pow, ← Finset.mul_sum, hu.2, mul_one]
  have hdot : (∑ z, u z * p z) = eps := by
    calc
      (∑ z, u z * p z) =
          ∑ z, (u z * uniformLottery Z z + eps * u z ^ 2) := by
        apply Finset.sum_congr rfl
        intro z _
        dsimp [p]
        ring
      _ = eps := by
        rw [Finset.sum_add_distrib, dot_uniform hu, ← Finset.mul_sum, hu.2, mul_one, zero_add]
  refine (support_eq_of_max (p := p) ?_ ?_).trans hdot
  · exact ⟨hps, by rw [hnorm, Real.sqrt_sq heps]⟩
  · intro q hq
    rw [hdot]
    have hbound := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u
      (fun z => q z - uniformLottery Z z)
    simp only [hu.2, Real.sqrt_one, one_mul, mul_sub, Finset.sum_sub_distrib, dot_uniform hu,
      sub_zero] at hbound
    exact hbound.trans hq.2

end Helpers

/-- **Support functions of menus.** Let `Z` be a finite set with `|Z| ≥ 2`,
`lotterySimplex Z` the probability simplex `Δ(Z)`, `tangentSphere Z` the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, `supportFunction Z A u = max_{p ∈ A} u · p`
(formalized as the `sSup` of the values on `A`; attainment is stated),
`menuMixture Z A B lam` the Minkowski mixture `λA + (1-λ)B`, and
`uniformLottery Z` the uniform lottery `p*`. For nonempty closed menus
`A, B ⊆ Δ(Z)`, `lam ∈ [0, 1]` and `u ∈ U`: the maximum over each menu is
attained and the support function is continuous on `U`; the mixture linearizes
the support function when both menus are convex; the union takes the pointwise
maximum; singletons evaluate the dot product (hence `σ_{p*} = 0`); and the
`ε`-ball around `p*` in `Δ(Z)` (Euclidean norm, as `Real.sqrt` of the sum of
squares) has constant support value `ε` for `0 ≤ ε ≤ 1 / |Z|`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix A, Lemma 6 (p. 289).
Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider
(1993, Theorem 1.7.5)); part 2 is used by Sarver in Appendix C.4. (not read; unverified) -/
public theorem menuSupportFunctions_mixture_union_singleton_ball
    (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z)
    (A B : Set (Z → ℝ))
    (hA_nonempty : A.Nonempty)
    (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z)
    (hB_nonempty : B.Nonempty)
    (hB_closed : IsClosed B)
    (hB_sub : B ⊆ lotterySimplex Z)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (u : Z → ℝ) (hu : u ∈ tangentSphere Z) :
    (∃ a ∈ A, supportFunction Z A u = ∑ z, u z * a z) ∧
    (∃ b ∈ B, supportFunction Z B u = ∑ z, u z * b z) ∧
    ContinuousOn (supportFunction Z A) (tangentSphere Z) ∧
    ContinuousOn (supportFunction Z B) (tangentSphere Z) ∧
    (Convex ℝ A → Convex ℝ B →
      supportFunction Z (menuMixture Z A B lam) u =
        lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u) ∧
    (supportFunction Z (A ∪ B) u =
      max (supportFunction Z A u) (supportFunction Z B u)) ∧
    (∀ p ∈ lotterySimplex Z, supportFunction Z {p} u = ∑ z, u z * p z) ∧
    (supportFunction Z {uniformLottery Z} u = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card Z : ℝ) →
      supportFunction Z {p ∈ lotterySimplex Z |
        Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps)
    := by
  obtain ⟨a, ha, hamax⟩ := exists_menu_max hA_nonempty hA_closed hA_sub u
  obtain ⟨b, hb, hbmax⟩ := exists_menu_max hB_nonempty hB_closed hB_sub u
  have hsa := support_eq_of_max ha hamax
  have hsb := support_eq_of_max hb hbmax
  refine ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩,
    (continuous_support hA_nonempty hA_closed hA_sub).continuousOn,
    (continuous_support hB_nonempty hB_closed hB_sub).continuousOn,
    ?_, ?_, fun p _ => support_singleton u p, ?_, support_ball hcard hu⟩
  · intro _ _
    have hmix (x y : Z → ℝ) :
        (∑ z, u z * (lam * x z + (1 - lam) * y z)) =
          lam * (∑ z, u z * x z) + (1 - lam) * (∑ z, u z * y z) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hsa, hsb, ← hmix]
    apply support_eq_of_max (p := fun z => lam * a z + (1 - lam) * b z)
    · exact ⟨a, ha, b, hb, rfl⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hmix, hmix]
      exact add_le_add (mul_le_mul_of_nonneg_left (hamax x hx) hlam.1)
        (mul_le_mul_of_nonneg_left (hbmax y hy) (sub_nonneg.mpr hlam.2))
  · rw [hsa, hsb]
    have hupper (q : Z → ℝ) (hq : q ∈ A ∪ B) :
        (∑ z, u z * q z) ≤ max (∑ z, u z * a z) (∑ z, u z * b z) :=
      hq.elim (fun h => (hamax q h).trans (le_max_left _ _))
        (fun h => (hbmax q h).trans (le_max_right _ _))
    rcases le_total (∑ z, u z * a z) (∑ z, u z * b z) with hab | hba
    · exact (support_eq_of_max (Set.mem_union_right A hb)
        (fun q hq => (hupper q hq).trans_eq (max_eq_right hab))).trans (max_eq_right hab).symm
    · exact (support_eq_of_max (Set.mem_union_left B ha)
        (fun q hq => (hupper q hq).trans_eq (max_eq_left hba))).trans (max_eq_left hba).symm
  · rw [support_singleton, dot_uniform hu]

end MathlibExt.Economics.MenuSupportFunctionsWanted
