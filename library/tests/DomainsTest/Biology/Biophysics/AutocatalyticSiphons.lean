/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.AutocatalyticSiphons
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for drainable and self-replicable siphons -/

open MathlibExt.Biology.Dynamics Domains.Biology.Biophysics.AutocatalyticSiphons

/-! ### `X → 2X` -/

private def doubling : RealExponentNetwork Unit Unit where
  src _ _ := 1
  prod _ _ := 2

private theorem doubling_isPositive : IsPositive doubling :=
  isPositive_iff.2 fun _ _ => ⟨zero_le_one, zero_le_two⟩

-- Firing the reaction once turns `1` into `2`.
private theorem doubling_isSelfReplicable : IsSelfReplicable doubling {()} :=
  isSelfReplicable_iff.2 ⟨fun _ => 1, fun _ => 2, isReactionPathway_iff.2
    (Relation.ReflTransGen.single (isDilution_iff.2 ⟨(), 0, fun _ => le_rfl,
      by funext; simp [doubling], by funext; simp [doubling]⟩)), fun _ _ => by norm_num⟩

example : IsSiphon doubling {()} :=
  isSiphon_iff.2 fun _ _ => ⟨(), Finset.mem_singleton_self _, by simp [doubling]⟩

-- A self-replicable set is critical.
example : IsCritical doubling {()} :=
  (criticalSiphons_drainable_selfReplicable doubling doubling_isPositive {()}).1
    (Or.inr doubling_isSelfReplicable)

/-! ### `X → 0` -/

private def decay : RealExponentNetwork Unit Unit where
  src _ _ := 1
  prod _ _ := 0

private theorem decay_isPositive : IsPositive decay :=
  isPositive_iff.2 fun _ _ => ⟨zero_le_one, le_rfl⟩

private theorem decay_isDrainable : IsDrainable decay {()} :=
  isDrainable_iff.2 ⟨fun _ => 1, fun _ => 0, isReactionPathway_iff.2
    (Relation.ReflTransGen.single (isDilution_iff.2 ⟨(), 0, fun _ => le_rfl,
      by funext; simp [decay], by funext; simp [decay]⟩)), fun _ _ => by norm_num⟩

-- No reaction produces `X`, so `{X}` is a siphon.
example : IsSiphon decay {()} :=
  isSiphon_iff.2 fun _ ⟨_, _, h⟩ => (h rfl).elim

example : IsCritical decay {()} :=
  (criticalSiphons_drainable_selfReplicable decay decay_isPositive {()}).1
    (Or.inl decay_isDrainable)

-- With rate one, `x(t) = e^{-t}` solves the mass-action system and tends to the boundary point
-- `0`, so the network is not persistent.
example : ¬ IsPersistent decay := by
  rw [isPersistent_iff]
  intro h
  have hsol : IsMassActionSolution decay (fun _ => 1) (fun t _ => Real.exp (-t)) := by
    rw [isMassActionSolution_iff]
    intro t _
    refine ⟨fun _ => (Real.exp_pos _).le, ?_⟩
    have hf : decay.massActionField (fun _ => 1) (fun _ => Real.exp (-t)) =
        fun _ => -Real.exp (-t) := by
      funext s
      simp [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, decay]
    rw [hf]
    refine (hasDerivAt_pi.2 fun _ => ?_).hasDerivWithinAt
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hlim : MapClusterPt (fun _ => (0 : ℝ)) Filter.atTop fun t (_ : Unit) => Real.exp (-t) :=
    (tendsto_pi_nhds.2 fun _ => Real.tendsto_exp_neg_atTop_nhds_zero).mapClusterPt
  exact lt_irrefl _ (h (fun _ => 1) (fun _ => one_pos) _ (fun _ => Real.exp_pos _) hsol _ hlim ())

/-! ### `X → 2Y`, `2X → Y` -/

private def twoReactions : RealExponentNetwork (Fin 2) (Fin 2) where
  src r := if r = 0 then ![1, 0] else ![2, 0]
  prod r := if r = 0 then ![0, 2] else ![0, 1]

private theorem twoReactions_isPositive : IsPositive twoReactions :=
  isPositive_iff.2 fun r s => by fin_cases r <;> fin_cases s <;> simp [twoReactions]

-- Every reaction consumes `X` and produces `Y`.
private theorem twoReactions_monotone {y y' : Fin 2 → ℝ}
    (h : IsReactionPathway twoReactions y y') : y' 0 ≤ y 0 ∧ y 1 ≤ y' 1 := by
  rw [isReactionPathway_iff] at h
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hd ih =>
    obtain ⟨r, w, -, rfl, rfl⟩ := isDilution_iff.1 hd
    fin_cases r <;> simp [twoReactions] at ih ⊢ <;> constructor <;> linarith [ih.1, ih.2]

private theorem twoReactions_isCritical : IsCritical twoReactions Finset.univ := by
  rw [isCritical_iff]
  rintro ⟨w, hw, -⟩
  obtain ⟨-, hne, hv⟩ := isPositiveConservationLaw_iff.1 hw
  have h0 := hv _ (Submodule.subset_span ⟨0, rfl⟩)
  have h1 := hv _ (Submodule.subset_span ⟨1, rfl⟩)
  simp [RealExponentNetwork.reactionVector, twoReactions, Fin.sum_univ_two] at h0 h1
  exact hne (funext fun s => by fin_cases s <;> simp <;> linarith)

-- The species set is a critical siphon that is neither drainable nor self-replicable, so it is
-- not a minimal critical siphon.
example : IsSiphon twoReactions Finset.univ :=
  isSiphon_iff.2 fun r _ => ⟨0, Finset.mem_univ _, by fin_cases r <;> simp [twoReactions]⟩

example : ¬ IsMinimalCriticalSiphon twoReactions Finset.univ := by
  intro hmin
  rcases (criticalSiphons_drainable_selfReplicable twoReactions twoReactions_isPositive
    Finset.univ).2.1 hmin with hd | hs
  · obtain ⟨y, y', h, hneg⟩ := isDrainable_iff.1 hd
    have := hneg 1 (Finset.mem_univ _)
    simp only [Pi.sub_apply] at this
    linarith [(twoReactions_monotone h).2]
  · obtain ⟨y, y', h, hpos⟩ := isSelfReplicable_iff.1 hs
    have := hpos 0 (Finset.mem_univ _)
    simp only [Pi.sub_apply] at this
    linarith [(twoReactions_monotone h).1]

-- `{X}` is a smaller critical siphon: no reaction produces `X`, and a conservation law supported
-- on `X` vanishes, since the first reaction consumes `X`.
example : IsSiphon twoReactions {0} ∧ IsCritical twoReactions {0} := by
  refine ⟨isSiphon_iff.2 fun r ⟨i, hi, h⟩ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    fin_cases r <;> simp [twoReactions] at h
  · rw [isCritical_iff]
    rintro ⟨w, hw, hwT⟩
    obtain ⟨-, hne, hv⟩ := isPositiveConservationLaw_iff.1 hw
    have h0 := hv _ (Submodule.subset_span ⟨0, rfl⟩)
    have hw1 : w 1 = 0 := by
      by_contra h
      exact absurd (hwT 1 h) (by decide)
    simp [RealExponentNetwork.reactionVector, twoReactions, Fin.sum_univ_two, hw1] at h0
    exact hne (funext fun s => by fin_cases s <;> simp [hw1, h0])

-- The critical-point form: `z = 0` vanishes exactly on the species set, and `z + H` meets the
-- open positive orthant.
example : ∃ z : Fin 2 → ℝ, (∀ s, 0 ≤ z s) ∧ (∀ s, z s = 0 ↔ s ∈ Finset.univ) ∧
    ∃ h ∈ twoReactions.stoichiometricSubspace, ∀ s, 0 < z s + h s :=
  ((isCritical_tfae twoReactions Finset.univ).out 1 3).1 twoReactions_isCritical

/-! ### `X → 2X`, `Y → X + Y` -/

private def growthWithY : RealExponentNetwork (Fin 2) (Fin 2) where
  src r := if r = 0 then ![1, 0] else ![0, 1]
  prod r := if r = 0 then ![2, 0] else ![1, 1]

-- No reaction changes `Y`, so the kernel form fails for `{Y}`: it is not critical.
example : ¬ IsCritical growthWithY {1} := by
  intro hc
  have h := ((isCritical_tfae growthWithY {1}).out 1 2).1 hc
  have := congrFun (h (fun _ => 1) (fun _ => zero_le_one) fun r => by
    fin_cases r <;> simp [RealExponentNetwork.reactionVector, growthWithY])
    ⟨1, Finset.mem_singleton_self _⟩
  simp at this

/-! ### `X → 2X`, `2X → X` -/

private def doublingBack : RealExponentNetwork Unit Bool where
  src r _ := if r then 1 else 2
  prod r _ := if r then 2 else 1

-- The two reactions at rate one cancel, so the network is consistent, and the self-replicable
-- set `{X}` is drainable.
example : IsDrainable doublingBack {()} := by
  have hpos : IsPositive doublingBack :=
    isPositive_iff.2 fun r _ => by cases r <;> norm_num [doublingBack]
  have hcons : IsConsistent doublingBack := isConsistent_iff.2 ⟨fun _ => 1, fun _ => one_pos, by
    funext s
    simp [RealExponentNetwork.reactionVector, doublingBack]
    norm_num⟩
  have hsr : IsSelfReplicable doublingBack {()} := isSelfReplicable_iff.2 ⟨fun _ => 1, fun _ => 2,
    isReactionPathway_iff.2 (Relation.ReflTransGen.single (isDilution_iff.2 ⟨true, 0,
      fun _ => le_rfl, by funext; simp [doublingBack], by funext; simp [doublingBack]⟩)),
    fun _ _ => by norm_num⟩
  exact ((criticalSiphons_drainable_selfReplicable doublingBack hpos {()}).2.2 hcons).2.2 hsr
