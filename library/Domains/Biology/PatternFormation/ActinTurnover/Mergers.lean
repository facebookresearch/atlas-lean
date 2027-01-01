/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ActinTurnover.Recursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A recursion over finite sets of sampled labels

Each ordered merger removes one label. The remaining terms of the stationary equation
can be collected on the left since the proposed transform does not depend on the labels.
-/

@[expose] public section

open MeasureTheory Finset

namespace Domains.Biology.PatternFormation.ActinTurnover

noncomputable section

variable {ι : Type*} (N : ℕ) (η : ProbabilityMeasure ℝ)

/-- Multiplier contributed by an offset at frequency `a`, including the population scaling. -/
def multiplier (a : ℝ) : ℂ := charFun (η : Measure ℝ) (a / Real.sqrt N)

/-- The offset multiplier lies in the closed unit disk. -/
theorem norm_multiplier_le (a : ℝ) : ‖multiplier N η a‖ ≤ 1 := norm_charFun_le_one _

/-- Coefficient of the stationary transform after subtracting all nonmerging terms. -/
def denominator (s : Finset ι) (a : ι → ℝ) : ℂ :=
  s.card * (N - 1 : ℂ) - (N - (s.card : ℂ)) * ∑ i ∈ s, multiplier N η (a i)

/-- For up to `N` sampled labels the denominator has norm at least the number of ordered
pairs of distinct sampled labels. -/
theorem denominator_bound {s : Finset ι} (a : ι → ℝ) (hs : s.card ≤ N) :
    (s.card : ℝ) * (s.card - 1 : ℝ) ≤ ‖denominator N η s a‖ := by
  have h₁ : (∑ i ∈ s, multiplier N η (a i)).re ≤ (s.card : ℝ) := by
    refine (Complex.re_le_norm _).trans ?_
    simpa using norm_sum_le_of_le s (fun i _ => norm_multiplier_le N η (a i))
  have h₂ : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  apply le_trans _ (Complex.re_le_norm _)
  unfold denominator
  rw [show (s.card : ℂ) = ↑(s.card : ℝ) by simp, show (N : ℂ) = ↑(N : ℝ) by simp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₂)]

/-- For `2 ≤ |s| ≤ N` the complex denominator in the stationary merger recursion is nonzero. -/
theorem denominator_ne_zero {s : Finset ι} (a : ι → ℝ) (hs : s.card ≤ N)
    (hk : 2 ≤ s.card) : denominator N η s a ≠ 0 := by
  have h : 1 < (s.card : ℝ) := by exact_mod_cast (show 1 < s.card by omega)
  exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by linarith) (by linarith))
    (denominator_bound N η a hs))

variable [DecidableEq ι]

/-- Truncate the ordered merger recursion after a specified number of rounds, assigning one
at the cutoff and when at most one label remains. -/
def iterateMergers : ℕ → Finset ι → (ι → ℝ) → ℂ
  | 0, _, _ => 1
  | n + 1, s, a =>
    if s.card ≤ 1 then 1 else
      (∑ i ∈ s, multiplier N η (a i) *
        ∑ j ∈ s.erase i, iterateMergers n (s.erase i) (merge a i j)) / denominator N η s a

/-- Recursively merge pairs of coefficients down to one label. For zero-sum weights on at
most `N` labels this gives the limiting expected phase. -/
def mergedTransform (s : Finset ι) (a : ι → ℝ) : ℂ := iterateMergers N η s.card s a

/-- The recursion terminates at the value one for at most one sampled label. -/
theorem mergedTransform_small {s : Finset ι} (a : ι → ℝ) (hk : s.card ≤ 1) :
    mergedTransform N η s a = 1 := by
  unfold mergedTransform
  cases h : s.card <;> simp [iterateMergers, hk]

/-- Above the terminal case, sum over ordered mergers and divide by the coefficient
of the stationary transform. -/
theorem mergedTransform_eq {s : Finset ι} (a : ι → ℝ) (hk : 2 ≤ s.card) :
    mergedTransform N η s a = (∑ i ∈ s, multiplier N η (a i) *
      ∑ j ∈ s.erase i, mergedTransform N η (s.erase i) (merge a i j)) / denominator N η s a := by
  unfold mergedTransform
  conv_lhs => rw [show s.card = s.card - 1 + 1 by omega, iterateMergers, ite_eq_right (by omega)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [card_erase_of_mem hi]

/-- The sum over possible mergers of a family bounded by `c` has norm at most the number
of ordered mergers times `c`, including the offset multiplier at the erased label. -/
private theorem norm_merger_sum_le (s : Finset ι) (a : ι → ℝ) (f : ι → ι → ℂ) (c : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s.erase i, ‖f i j‖ ≤ c) :
    ‖∑ i ∈ s, multiplier N η (a i) * ∑ j ∈ s.erase i, f i j‖ ≤
      (s.card : ℝ) * (s.card - 1 : ℝ) * c := by
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le s fun i hi => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplier_le N η _)).trans ?_
  simpa only [sum_const, nsmul_eq_mul, cast_card_erase_of_mem hi] using
    norm_sum_le_of_le (s.erase i) (hf i hi)

/-- The recursive transform on at most `N` labels has norm at most one. -/
theorem norm_mergedTransform_le (s : Finset ι) (a : ι → ℝ) (hs : s.card ≤ N) :
    ‖mergedTransform N η s a‖ ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hk : s.card ≤ 1
    · simp [mergedTransform_small N η a hk]
    have hk' : 2 ≤ s.card := by omega
    rw [mergedTransform_eq N η a hk', norm_div, div_le_iff₀ (norm_pos_iff.mpr
      (denominator_ne_zero N η a hs hk')), one_mul]
    refine le_trans (norm_merger_sum_le N η s a _ 1 ?_) ?_
    · intro i hi j _
      exact ih _ (erase_ssubset hi) _ ((card_le_card (erase_subset _ _)).trans hs)
    · simpa using denominator_bound N η a hs

end

end Domains.Biology.PatternFormation.ActinTurnover
