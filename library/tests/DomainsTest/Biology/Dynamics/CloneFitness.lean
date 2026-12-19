/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.CloneFitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Clone fitness examples

`DomainsTest.Biology.Dynamics.CloneFitness.birth_times` checks the three chronological slots.
Concrete chain and branching trees with three mutations, unequal positive counts, and birth
fraction `1/4` check the closed-form characterization conditional on interval models.
`DomainsTest.Biology.Dynamics.CloneFitness.interval_trajectory` constructs a one-mutation
interval model with an exponential trajectory and checks the characterization and residual
objectives of `WantedExt.Biology.CloneFitnessWanted.heuristicFit_iff_closedForm`.
`DomainsTest.Biology.Dynamics.CloneFitness.star_interval_trajectory` constructs both birth
resets for a two-mutation star with unequal positive counts and two distinct compatible orders.
It checks the previous interval at local time `1/2`, a mutation likelihood strictly between zero
and one, positive parent abundances, the log identity, and existence of a maximizing order.
-/

public section

namespace DomainsTest.Biology.Dynamics.CloneFitness

open WantedExt.Biology.CloneFitnessWanted
open MathlibExt.Biology.Dynamics.Replicator

private def chain : Fin 4 → Fin 4 := ![0, 0, 1, 2]

private def branching : Fin 4 → Fin 4 := ![0, 0, 1, 1]

private def counts : Fin 4 → ℕ := ![7, 3, 5, 2]

private theorem chain_root : ∀ i, (chain^[3]) i = 0 := by decide

private theorem branching_root : ∀ i, (branching^[3]) i = 0 := by decide

private theorem chain_compatible : Compatible chain (1 : Equiv.Perm (Fin 3)) := by
  intro i
  fin_cases i <;> decide

private theorem branching_compatible : Compatible branching (1 : Equiv.Perm (Fin 3)) := by
  intro i
  fin_cases i <;> decide

private theorem counts_pos : ∀ i, 0 < counts i := by decide

private theorem concrete_times : birthTime (1 : Equiv.Perm (Fin 3)) 2 =
    (fun i => (i.val : ℝ) / 2) := by
  funext i
  change (((i.val + 1 : ℕ) : ℝ) - 1) / 2 = (i.val : ℝ) / 2
  simp

/-- `DomainsTest.Biology.Dynamics.CloneFitness.birth_times` computes all three birth slots. -/
public theorem birth_times : birthTime (1 : Equiv.Perm (Fin 3)) 2 0 = 0 ∧
    birthTime (1 : Equiv.Perm (Fin 3)) 2 1 = 1 / 2 ∧
    birthTime (1 : Equiv.Perm (Fin 3)) 2 2 = 1 := by
  rw [concrete_times]
  norm_num

private theorem branching_ancestors : ancestors branching (3 : Fin 4) = {0, 2} := by
  ext j
  simp only [ancestors, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j
  · norm_num
    exact ⟨1, by decide, rfl⟩
  · norm_num
    rintro k hk h
    interval_cases k <;> norm_num [Function.iterate_succ_apply, branching] at h
  · norm_num
    exact ⟨0, by decide, rfl⟩

private theorem chain_ancestors : ancestors chain (3 : Fin 4) = Finset.univ := by
  ext j
  simp only [ancestors, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  fin_cases j
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩

example : Compatible branching (Equiv.swap (1 : Fin 3) 2) := by
  intro i
  fin_cases i <;> decide

private theorem swap_birth_times : birthTime (Equiv.swap (1 : Fin 3) 2) 2 =
    ![0, 1, 1 / 2] := by
  funext i
  change (((((Equiv.swap (1 : Fin 3) 2) i).val + 1 : ℕ) : ℝ) - 1) / 2 = _
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

example : ¬ Compatible branching (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have hi := h 1
  change 2 < 1 at hi
  omega

example : fitnessEstimate branching 1 2 (1 / 4) counts (3 : Fin 4) =
    1 - 2 * (Real.log (7 / 9) / 3 + Real.log (1 / 2)) := by
  unfold fitnessEstimate
  rw [branching_ancestors]
  norm_num [position, branching, counts]

example : fitnessEstimate branching (Equiv.swap (1 : Fin 3) 2) 2 (1 / 4) counts
    (3 : Fin 4) = 1 - 2 * (Real.log (7 / 9) / 3 + Real.log (1 / 2) / 2) := by
  unfold fitnessEstimate
  rw [branching_ancestors]
  norm_num [position, branching, counts, Equiv.swap_apply_def]

example : fitnessEstimate chain 1 2 (1 / 4) counts (3 : Fin 4) =
    1 - 2 * (Real.log (7 / 9) / 3 + Real.log (1 / 5) / 2 + Real.log (5 / 6)) := by
  unfold fitnessEstimate
  rw [chain_ancestors]
  norm_num [Fin.sum_univ_succ, position, chain, counts]
  ring

example (Z : Equiv.Perm (Fin 3) → Fin 3 → ℝ → Fin 4 → ℝ)
    (hZ : ∀ ρ, Compatible chain ρ →
      IntervalModel chain ρ 2 (1 / 4) (fitnessEstimate chain ρ 2 (1 / 4) counts) (Z ρ))
    (r t : Fin 3 → ℝ) (τ : ℝ) (f : Fin 4 → ℝ) :
    HeuristicFit chain 1 2 1 (1 / 4) counts r t τ f ↔
      r = (fun _ => 2) ∧ t = (fun i => (i.val : ℝ) / 2) ∧ τ = 3 / 2 ∧
        f = fitnessEstimate chain 1 2 (1 / 4) counts := by
  simpa [concrete_times] using
    (heuristicFit_iff_closedForm 3 (by decide) chain rfl chain_root 1 chain_compatible
      2 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      counts counts_pos Z hZ).1 r t τ f

example (Z : Equiv.Perm (Fin 3) → Fin 3 → ℝ → Fin 4 → ℝ)
    (hZ : ∀ ρ, Compatible branching ρ →
      IntervalModel branching ρ 2 (1 / 4)
        (fitnessEstimate branching ρ 2 (1 / 4) counts) (Z ρ))
    (r t : Fin 3 → ℝ) (τ : ℝ) (f : Fin 4 → ℝ) :
    HeuristicFit branching (Equiv.swap (1 : Fin 3) 2) 2 1 (1 / 4) counts r t τ f ↔
      r = (fun _ => 2) ∧ t = ![0, 1, 1 / 2] ∧ τ = 3 / 2 ∧
        f = fitnessEstimate branching (Equiv.swap (1 : Fin 3) 2) 2 (1 / 4) counts := by
  have hμ : Compatible branching (Equiv.swap (1 : Fin 3) 2) := by
    intro i
    fin_cases i <;> decide
  simpa [swap_birth_times] using
    (heuristicFit_iff_closedForm 3 (by decide) branching rfl branching_root
      (Equiv.swap (1 : Fin 3) 2) hμ 2 1 (1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) counts counts_pos Z hZ).1 r t τ f

example (Z : Equiv.Perm (Fin 3) → Fin 3 → ℝ → Fin 4 → ℝ)
    (hZ : ∀ ρ, Compatible branching ρ →
      IntervalModel branching ρ 2 (1 / 4)
        (fitnessEstimate branching ρ 2 (1 / 4) counts) (Z ρ)) :
    fitnessEstimate branching 1 2 (1 / 4) counts 0 = 1 ∧
    (∀ i : Fin 3, 0 < 3 / 2 - birthTime (1 : Equiv.Perm (Fin 3)) 2 i) ∧
    (∀ ρ, Compatible branching ρ ↔
      ∀ i j : Fin 3, j ∈ ancestors branching i.succ → j ≠ i →
        position ρ j.succ < position ρ i.succ) ∧
    (∀ ρ, Compatible branching ρ →
      (∀ i, 0 < beforeBirth ρ 2 (Z ρ) i (branching i.succ)) ∧
      mutationLogLikelihood branching ρ 2 (Z ρ) =
        Real.log (mutationLikelihood branching ρ 2 (Z ρ))) ∧
    (∃ ρ, Compatible branching ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood branching κ 2 (Z κ))
        {κ | Compatible branching κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood branching κ 2 (Z κ))
        {κ | Compatible branching κ} ρ) := by
  have h := heuristicFit_iff_closedForm 3 (by decide) branching rfl branching_root 1
    branching_compatible 2 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    counts counts_pos Z hZ
  exact ⟨h.2.1, fun i => (h.2.2.1 i).2, h.2.2.2⟩

private def singleTree : Fin 2 → Fin 2 := fun _ => 0

private def singleCounts : Fin 2 → ℕ := ![7, 3]

private noncomputable def singleFitness : Fin 2 → ℝ :=
  fitnessEstimate singleTree 1 2 (1 / 4) singleCounts

private noncomputable def singleTrajectory
    (_ρ : Equiv.Perm (Fin 1)) (_k : Fin 1) (t : ℝ) (j : Fin 2) : ℝ :=
  twoClonePath (1 / 4) (singleFitness 1) (singleFitness 0) t (j == 1)

private theorem single_interval (ρ : Equiv.Perm (Fin 1)) :
    IntervalModel singleTree ρ 2 (1 / 4)
      (fitnessEstimate singleTree ρ 2 (1 / 4) singleCounts) (singleTrajectory ρ) := by
  have hρ : ρ = 1 := Subsingleton.elim _ _
  subst ρ
  constructor
  · intro k
    refine ⟨fun j t _ => ?_⟩
    have hc := (((hasDerivAt_id' t).const_mul (singleFitness 1)).exp).const_mul (1 / 4 : ℝ)
    have hp := (((hasDerivAt_id' t).const_mul (singleFitness 0)).exp).const_mul (1 - 1 / 4 : ℝ)
    have hd : (1 - 1 / 4 : ℝ) * Real.exp (singleFitness 0 * t) +
        (1 / 4 : ℝ) * Real.exp (singleFitness 1 * t) ≠ 0 :=
      (add_pos (mul_pos (by norm_num) (Real.exp_pos _))
        (mul_pos (by norm_num) (Real.exp_pos _))).ne'
    fin_cases j
    · convert hp.div (hp.add hc) hd using 1
      · rfl
      · simp [singleTrajectory, twoClonePath, meanFitness, Fin.sum_univ_two, singleFitness]
        field_simp
    · convert hc.div (hp.add hc) hd using 1
      · rfl
      · simp [singleTrajectory, twoClonePath, meanFitness, Fin.sum_univ_two, singleFitness]
        field_simp
  · intro i j
    fin_cases i
    fin_cases j <;> norm_num [singleTrajectory, twoClonePath, beforeBirth, singleTree]

/-- `DomainsTest.Biology.Dynamics.CloneFitness.interval_trajectory` checks an explicit interval
model, its mean-spacing fit, positive parent abundance, the log identity, and a maximizing order. -/
private theorem interval_trajectory :
    (∀ ρ, IntervalModel singleTree ρ 2 (1 / 4)
      (fitnessEstimate singleTree ρ 2 (1 / 4) singleCounts) (singleTrajectory ρ)) ∧
    HeuristicFit singleTree 1 2 1 (1 / 4) singleCounts (fun _ => 2)
      (birthTime 1 2) (1 / 2) singleFitness ∧
    (∀ ρ, Compatible singleTree ρ →
      (∀ i, 0 < beforeBirth ρ 2 (singleTrajectory ρ) i (singleTree i.succ)) ∧
      mutationLogLikelihood singleTree ρ 2 (singleTrajectory ρ) =
        Real.log (mutationLikelihood singleTree ρ 2 (singleTrajectory ρ))) ∧
    (∃ ρ, Compatible singleTree ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood singleTree κ 2 (singleTrajectory κ))
        {κ | Compatible singleTree κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood singleTree κ 2 (singleTrajectory κ))
        {κ | Compatible singleTree κ} ρ) := by
  have hμ : Compatible singleTree (1 : Equiv.Perm (Fin 1)) := by
    intro i
    fin_cases i
    decide
  have h := heuristicFit_iff_closedForm 1 (by decide) singleTree rfl (by decide) 1 hμ
    2 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    singleCounts (by decide) singleTrajectory (fun ρ _ => single_interval ρ)
  exact ⟨single_interval, (h.1 _ _ _ _).mpr ⟨rfl, rfl, by norm_num, rfl⟩, h.2.2.2.2⟩

private noncomputable def exponentialPath (f w : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) : ℝ :=
  w j * Real.exp (f j * t) / ∑ l, w l * Real.exp (f l * t)

private theorem exponential_denominator_pos (f w : Fin 3 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₀ : 0 < w 0) (t : ℝ) :
    0 < ∑ j, w j * Real.exp (f j * t) := by
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨0, Finset.mem_univ _, mul_pos hw₀ (Real.exp_pos _)⟩

private theorem exponential_solution (f w : Fin 3 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₀ : 0 < w 0) :
    IsSolution (fun _ => f) (exponentialPath f w) := by
  refine ⟨fun j t _ => ?_⟩
  have hnum (l : Fin 3) :=
    (((hasDerivAt_id' t).const_mul (f l)).exp).const_mul (w l)
  have hden := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hnum l)
  convert (hnum j).div hden (exponential_denominator_pos f w hw hw₀ t).ne' using 1
  · rfl
  · have hne := (exponential_denominator_pos f w hw hw₀ t).ne'
    simp only [exponentialPath, meanFitness, mul_one, div_mul_eq_mul_div,
      ← Finset.sum_div, ← mul_assoc]
    generalize hd : (∑ l, w l * Real.exp (f l * t)) = d at hne ⊢
    field_simp [hne]

private theorem exponential_initial (f w : Fin 3 → ℝ) (hs : ∑ j, w j = 1) :
    exponentialPath f w 0 = w := by
  funext j
  simp [exponentialPath, hs]

private theorem exponential_nonneg (f w : Fin 3 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₀ : 0 < w 0) (t : ℝ) (j : Fin 3) :
    0 ≤ exponentialPath f w t j := by
  exact div_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le)
    (exponential_denominator_pos f w hw hw₀ t).le

private theorem exponential_sum (f w : Fin 3 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₀ : 0 < w 0) (t : ℝ) :
    ∑ j, exponentialPath f w t j = 1 := by
  simp only [exponentialPath, ← Finset.sum_div]
  exact div_self (exponential_denominator_pos f w hw hw₀ t).ne'

private def star : Fin 3 → Fin 3 := ![0, 0, 0]

private def starCounts : Fin 3 → ℕ := ![7, 3, 5]

private noncomputable def starFitness (ρ : Equiv.Perm (Fin 2)) : Fin 3 → ℝ :=
  fitnessEstimate star ρ 2 (1 / 4) starCounts

private noncomputable def firstWeights (ρ : Equiv.Perm (Fin 2)) : Fin 3 → ℝ :=
  ![3 / 4, if ρ 0 = 0 then 1 / 4 else 0, if ρ 1 = 0 then 1 / 4 else 0]

private noncomputable def secondWeights (ρ : Equiv.Perm (Fin 2)) : Fin 3 → ℝ :=
  let x := exponentialPath (starFitness ρ) (firstWeights ρ) (1 / 2)
  ![3 / 4 * x 0, if ρ 0 = 1 then 1 / 4 * x 0 else x 1,
    if ρ 1 = 1 then 1 / 4 * x 0 else x 2]

private noncomputable def starTrajectory (ρ : Equiv.Perm (Fin 2)) (k : Fin 2) :
    ℝ → Fin 3 → ℝ :=
  exponentialPath (starFitness ρ) (if k = 0 then firstWeights ρ else secondWeights ρ)

private theorem star_orders (ρ : Equiv.Perm (Fin 2)) :
    ρ = 1 ∨ ρ = Equiv.swap 0 1 := by
  have hne : (ρ 0).val ≠ (ρ 1).val := by
    intro h
    have := ρ.injective (Fin.ext h)
    norm_num at this
  by_cases h : (ρ 0).val = 0
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact Fin.ext h
    · apply Fin.ext
      have := (ρ 1).isLt
      change (ρ 1).val = 1
      omega
  · right
    have h₀ : ρ 0 = 1 := Fin.ext (by have := (ρ 0).isLt; omega)
    have h₁ : ρ 1 = 0 := Fin.ext (by have := (ρ 1).isLt; omega)
    apply Equiv.ext
    intro i
    fin_cases i <;> simp [h₀, h₁]

private theorem star_compatible (ρ : Equiv.Perm (Fin 2)) : Compatible star ρ := by
  intro i
  fin_cases i <;> exact Nat.zero_lt_succ _

private theorem first_weights_properties (ρ : Equiv.Perm (Fin 2)) :
    (∀ j, 0 ≤ firstWeights ρ j) ∧ 0 < firstWeights ρ 0 ∧
      (∑ j, firstWeights ρ j) = 1 := by
  rcases star_orders ρ with rfl | rfl <;>
    constructor
  all_goals
    first
    | intro j; fin_cases j <;> norm_num [firstWeights, Equiv.swap_apply_def]
    | norm_num [firstWeights, Fin.sum_univ_succ, Equiv.swap_apply_def]

private theorem first_path_pos (ρ : Equiv.Perm (Fin 2)) (t : ℝ) :
    0 < exponentialPath (starFitness ρ) (firstWeights ρ) t 0 := by
  have hw := first_weights_properties ρ
  exact div_pos (mul_pos hw.2.1 (Real.exp_pos _))
    (exponential_denominator_pos _ _ hw.1 hw.2.1 t)

private theorem second_weights_properties (ρ : Equiv.Perm (Fin 2)) :
    (∀ j, 0 ≤ secondWeights ρ j) ∧ 0 < secondWeights ρ 0 ∧
      (∑ j, secondWeights ρ j) = 1 := by
  have hw := first_weights_properties ρ
  have hx := exponential_nonneg (starFitness ρ) (firstWeights ρ) hw.1 hw.2.1 (1 / 2)
  have hx₀ := first_path_pos ρ (1 / 2)
  have hs := exponential_sum (starFitness ρ) (firstWeights ρ) hw.1 hw.2.1 (1 / 2)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact mul_nonneg (by norm_num) (hx 0)
    · change 0 ≤ if ρ 0 = 1 then _ else _
      split_ifs
      · exact mul_nonneg (by norm_num) (hx 0)
      · exact hx 1
    · change 0 ≤ if ρ 1 = 1 then _ else _
      split_ifs
      · exact mul_nonneg (by norm_num) (hx 0)
      · exact hx 2
  · simpa [secondWeights] using mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hx₀
  · rcases star_orders ρ with rfl | rfl
    · have ha : exponentialPath (starFitness 1) (firstWeights 1) (1 / 2) 2 = 0 := by
        simp [exponentialPath, firstWeights]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs ⊢
      norm_num [secondWeights, ha] at hs ⊢
      linarith
    · have ha : exponentialPath (starFitness (Equiv.swap 0 1))
          (firstWeights (Equiv.swap 0 1)) (1 / 2) 1 = 0 := by
        norm_num [exponentialPath, firstWeights, Equiv.swap_apply_def]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs ⊢
      norm_num [secondWeights, Equiv.swap_apply_def, ha] at hs ⊢
      linarith

private theorem star_initial (ρ : Equiv.Perm (Fin 2)) (k : Fin 2) :
    starTrajectory ρ k 0 = if k = 0 then firstWeights ρ else secondWeights ρ := by
  fin_cases k
  · exact exponential_initial _ _ (first_weights_properties ρ).2.2
  · exact exponential_initial _ _ (second_weights_properties ρ).2.2

private theorem star_interval (ρ : Equiv.Perm (Fin 2)) :
    IntervalModel star ρ 2 (1 / 4) (starFitness ρ) (starTrajectory ρ) := by
  constructor
  · intro k
    have hfirst := first_weights_properties ρ
    have hsecond := second_weights_properties ρ
    fin_cases k
    · exact exponential_solution _ _ hfirst.1 hfirst.2.1
    · exact exponential_solution _ _ hsecond.1 hsecond.2.1
  · intro i j
    rcases star_orders ρ with rfl | rfl <;>
      fin_cases i <;> fin_cases j <;>
      (simp only [star_initial]
       norm_num [starTrajectory, beforeBirth, star, firstWeights, secondWeights,
         Equiv.swap_apply_def])

private theorem first_path_lt_one (ρ : Equiv.Perm (Fin 2)) (t : ℝ) :
    exponentialPath (starFitness ρ) (firstWeights ρ) t 0 < 1 := by
  have hw := first_weights_properties ρ
  have hs := exponential_sum (starFitness ρ) (firstWeights ρ) hw.1 hw.2.1 t
  have hx₁ := exponential_nonneg (starFitness ρ) (firstWeights ρ) hw.1 hw.2.1 t 1
  have hx₂ := exponential_nonneg (starFitness ρ) (firstWeights ρ) hw.1 hw.2.1 t 2
  have hc : 0 < firstWeights ρ (ρ.symm 0).succ := by
    rcases star_orders ρ with rfl | rfl
    · change 0 < (1 / 4 : ℝ)
      norm_num
    · norm_num [firstWeights, Equiv.swap_apply_def]
  have hchild : 0 < exponentialPath (starFitness ρ) (firstWeights ρ) t
      (ρ.symm 0).succ := div_pos (mul_pos hc (Real.exp_pos _))
        (exponential_denominator_pos _ _ hw.1 hw.2.1 t)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change exponentialPath (starFitness ρ) (firstWeights ρ) t 0 +
    (exponentialPath (starFitness ρ) (firstWeights ρ) t 1 +
      exponentialPath (starFitness ρ) (firstWeights ρ) t 2) = 1 at hs
  rcases star_orders ρ with rfl | rfl
  · change 0 < exponentialPath (starFitness 1) (firstWeights 1) t 1 at hchild
    linarith
  · norm_num [Equiv.swap_apply_def] at hchild
    linarith

private theorem star_likelihood (ρ : Equiv.Perm (Fin 2)) :
    mutationLikelihood star ρ 2 (starTrajectory ρ) = starTrajectory ρ 0 (1 / 2) 0 := by
  rcases star_orders ρ with rfl | rfl <;>
    norm_num [mutationLikelihood, Fin.prod_univ_two, beforeBirth, star,
      Equiv.swap_apply_def]

private theorem star_likelihood_bounds (ρ : Equiv.Perm (Fin 2)) :
    0 < mutationLikelihood star ρ 2 (starTrajectory ρ) ∧
      mutationLikelihood star ρ 2 (starTrajectory ρ) < 1 := by
  rw [star_likelihood]
  exact ⟨first_path_pos ρ _, first_path_lt_one ρ _⟩

private theorem star_previous_interval (ρ : Equiv.Perm (Fin 2)) :
    beforeBirth ρ 2 (starTrajectory ρ) (ρ.symm 1) 0 =
      starTrajectory ρ 0 (1 / 2) 0 := by
  norm_num [beforeBirth]

private theorem star_candidates :
    (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 ∧
      Compatible star 1 ∧ Compatible star (Equiv.swap 0 1) := by
  refine ⟨?_, star_compatible _, star_compatible _⟩
  intro h
  have := congrArg (fun ρ : Equiv.Perm (Fin 2) => ρ 0) h
  norm_num at this

/-- `DomainsTest.Biology.Dynamics.CloneFitness.star_interval_trajectory` constructs reset
interval models for both orders of a two-mutation star and checks the trajectory-derived parent
abundances, log identity, and maximum over distinct compatible orders. -/
private theorem star_interval_trajectory :
    (∀ ρ, IntervalModel star ρ 2 (1 / 4) (starFitness ρ) (starTrajectory ρ)) ∧
    ((1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 ∧
      Compatible star 1 ∧ Compatible star (Equiv.swap 0 1)) ∧
    (∀ ρ, beforeBirth ρ 2 (starTrajectory ρ) (ρ.symm 1) 0 =
      starTrajectory ρ 0 (1 / 2) 0) ∧
    (∀ ρ, mutationLikelihood star ρ 2 (starTrajectory ρ) =
      starTrajectory ρ 0 (1 / 2) 0) ∧
    (∀ ρ, 0 < mutationLikelihood star ρ 2 (starTrajectory ρ) ∧
      mutationLikelihood star ρ 2 (starTrajectory ρ) < 1) ∧
    (∀ ρ, Compatible star ρ →
      (∀ i, 0 < beforeBirth ρ 2 (starTrajectory ρ) i (star i.succ)) ∧
      mutationLogLikelihood star ρ 2 (starTrajectory ρ) =
        Real.log (mutationLikelihood star ρ 2 (starTrajectory ρ))) ∧
    (∃ ρ, Compatible star ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood star κ 2 (starTrajectory κ))
        {κ | Compatible star κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood star κ 2 (starTrajectory κ))
        {κ | Compatible star κ} ρ) := by
  have h := heuristicFit_iff_closedForm 2 (by decide) star rfl (by decide) 1
    (star_compatible _) 2 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) starCounts (by decide) starTrajectory (fun ρ _ => star_interval ρ)
  exact ⟨star_interval, star_candidates, star_previous_interval, star_likelihood,
    star_likelihood_bounds, h.2.2.2.2⟩

end DomainsTest.Biology.Dynamics.CloneFitness
