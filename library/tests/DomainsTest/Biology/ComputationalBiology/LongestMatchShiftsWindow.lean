/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.LongestMatchShiftsWindow
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests of the longest exact match with shifts

The first examples evaluate the model on the sequences `X_i = i` and `Y_j = j + 1`, which agree
only along the shift `i = j + 1`: among their first `5` letters, the longest match with shifts has
length `4`. The last example applies
`WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted.ae_eventually_longestMatch_window`
to independent fair coin flips, for which `p = 1 / 2`, so that its logarithms are to base `2`.
-/

namespace DomainsTest.Biology.ComputationalBiology.LongestMatchShiftsWindow

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

/-! ### The model on two shifted sequences -/

example : MatchAt (fun i : ℕ => i) (fun j => j + 1) 1 0 4 := fun k _ _ => by
  dsimp only
  omega

example : ¬MatchAt (fun i : ℕ => i) (fun j => j + 1) 0 0 1 := fun h => by
  have h₁ := h 1 le_rfl le_rfl
  dsimp only at h₁
  omega

/-- Among the first `5` letters of `X_i = i` and `Y_j = j + 1`, the longest match with shifts
lines up `X₂, …, X₅` with `Y₁, …, Y₄`; no match of length `5` fits. -/
private lemma longestMatch_id_succ : longestMatch (fun i : ℕ => i) (fun j => j + 1) 5 = 4 := by
  refine le_antisymm (csSup_le ⟨0, 0, 0, by simp, by simp, fun k h₁ h₂ => by omega⟩ ?_)
    (le_csSup ⟨5, fun m ⟨i, j, hi, _, _⟩ => by omega⟩
      ⟨1, 0, by omega, by omega, fun k _ _ => by dsimp only; omega⟩)
  rintro m ⟨i, j, hi, hj, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · have h₁ := h 1 le_rfl hm
    dsimp only at h₁
    omega

example : longestMatch (fun i : ℕ => i) (fun j => j + 1) 5 = 4 :=
  longestMatch_id_succ

/- `M` reads the first sequence at `Sum.inl` and the second at `Sum.inr`. -/
example : M (fun a (_ : Unit) => Sum.elim (fun i : ℕ => i) (fun j => j + 1) a) 5 () = 4 :=
  longestMatch_id_succ

/-! ### Independent fair coin flips -/

/-- A fair coin: `true` and `false` each have probability `1 / 2`. -/
private noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin := by
  constructor
  norm_num [coin]
  exact ENNReal.inv_two_add_inv_two

/-- Independent fair coin flips at every index of both sequences. -/
private noncomputable def coinLaw : Measure (ℕ ⊕ ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ⊕ ℕ => coin

private instance instIsProbabilityMeasureCoinLaw : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

private lemma coinLaw_iid : IIDLetters coinLaw (fun a ω => ω a) := by
  refine ⟨fun a => measurable_pi_apply _, ?_, ?_⟩
  · have h := iIndepFun_infinitePi (P := fun _ : ℕ ⊕ ℕ => coin)
      (X := fun _ => id) (fun _ => measurable_id)
    exact h.precomp (Sum.map_injective.mpr ⟨Nat.succ_injective, Nat.succ_injective⟩)
  · intro a
    refine ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩
    simp only [coinLaw, Measure.infinitePi_map_eval]

private lemma coinLaw_both (b : Bool) :
    coinLaw {ω | ω (Sum.inl 1) = b ∧ ω (Sum.inr 1) = b} = 1 / 4 := by
  have hs : {ω : ℕ ⊕ ℕ → Bool | ω (Sum.inl 1) = b ∧ ω (Sum.inr 1) = b} =
      Set.pi ({Sum.inl 1, Sum.inr 1} : Finset (ℕ ⊕ ℕ)) fun _ => {b} := by
    ext ω
    simp
  rw [hs, coinLaw, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton b,
    Finset.prod_pair (by simp)]
  cases b <;> norm_num [coin] <;> rw [← ENNReal.mul_inv (by simp) (by simp)] <;> norm_num

/-- Two independent fair coin flips agree with probability `p = 1 / 2`. -/
private lemma matchProb_coinLaw : matchProb coinLaw (fun a ω => ω a) = 1 / 2 := by
  have hs : {ω : ℕ ⊕ ℕ → Bool | ω (Sum.inl 1) = ω (Sum.inr 1)} =
      {ω | ω (Sum.inl 1) = true ∧ ω (Sum.inr 1) = true} ∪
        {ω | ω (Sum.inl 1) = false ∧ ω (Sum.inr 1) = false} := by
    ext ω
    cases h₁ : ω (Sum.inl 1) <;> cases h₂ : ω (Sum.inr 1) <;> simp [h₁, h₂]
  have hd : Disjoint {ω : ℕ ⊕ ℕ → Bool | ω (Sum.inl 1) = true ∧ ω (Sum.inr 1) = true}
      {ω | ω (Sum.inl 1) = false ∧ ω (Sum.inr 1) = false} :=
    Set.disjoint_left.mpr fun ω h₁ h₂ => by simp_all
  have hm : MeasurableSet {ω : ℕ ⊕ ℕ → Bool | ω (Sum.inl 1) = false ∧ ω (Sum.inr 1) = false} :=
    (measurableSet_eq_fun (measurable_pi_apply (Sum.inl 1)) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (Sum.inr 1)) measurable_const)
  rw [matchProb, measureReal_def, hs, measure_union hd hm, coinLaw_both, coinLaw_both,
    ENNReal.toReal_add (by norm_num) (by norm_num), ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num

/-- For independent fair coin flips, almost surely, for all large `n`,
`-5 < (M_n - 2 log₂ n) / log₂ log₂ n < 2`: the second-order window with `ε = 1`. -/
example : ∀ᵐ ω ∂coinLaw, ∀ᶠ n : ℕ in atTop,
    -5 < ((M (fun a ω => ω a) n ω : ℝ) - 2 * Real.logb 2 n) / Real.logb 2 (Real.logb 2 n) ∧
      ((M (fun a ω => ω a) n ω : ℝ) - 2 * Real.logb 2 n) / Real.logb 2 (Real.logb 2 n) < 2 := by
  have h := ae_eventually_longestMatch_window coinLaw (fun a ω => ω a) coinLaw_iid
    (by rw [matchProb_coinLaw]; norm_num) (by rw [matchProb_coinLaw]; norm_num) 1 one_pos
  rw [matchProb_coinLaw, one_div, inv_inv, show (-4 : ℝ) - 1 = -5 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num] at h
  exact h

end DomainsTest.Biology.ComputationalBiology.LongestMatchShiftsWindow
