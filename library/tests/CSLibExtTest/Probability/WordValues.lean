/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.WordValues
import CSLibExt.Probability.WordCylinders
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log

/-! # Boundary cases of nondeterministic word probabilities -/

open Cslib.Automata.WordProbability MeasureTheory Filter
open scoped ENNReal

namespace WordProbabilityTest

private def fork : WeightedNFA Bool Bool where
  start := {false}
  accept := Set.univ
  step _ a := if a then ∅ else Set.univ
  weight _ _ t _ := if t then 5 else -2

private def branch (t : Bool) : fork.FiniteRun [false] where
  first := false
  last := t
  starts := rfl
  accepts := Set.mem_univ _
  path := .cons t false t false [] (by simp [fork]) (.nil t)

/-- The expensive accepting run exists; the value is nevertheless the cheaper weight. -/
private theorem fork_minimum : fork.pathSum (branch true).path = 5 ∧
    fork.sumValue [false] = ((-2 : ℝ) : EReal) := by
  have cost (t : Bool) : fork.pathSum (branch t).path = if t then (5 : ℚ) else -2 := by
    change fork.pathSum (.cons t false t false [] _ (.nil t)) = _
    rw [WeightedNFA.pathSum_cons, WeightedNFA.pathSum_nil, add_zero]
    rfl
  constructor
  · exact cost true
  apply le_antisymm
  · refine (iInf_le (fun r : fork.FiniteRun [false] => ((fork.pathSum r.path : ℝ) : EReal))
      (branch false)).trans ?_
    rw [cost]
    norm_num
  · apply le_iInf
    intro r
    apply EReal.coe_le_coe_iff.mpr
    obtain ⟨s, t, hs, ht, p⟩ := r
    cases p with
    | cons j s t _ _ _ p =>
      cases p
      cases t <;> norm_num [fork]

private theorem blocked_letter : fork.sumValue [true] = ⊤ := by
  rw [fork.sumValue_eq_top_iff]
  simp [NFA.mem_accepts, NFA.evalFrom, NFA.stepSet, fork]

private instance : MeasurableSpace (List Bool) := ⊤
private instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

private theorem stop_and_cylinder :
    (StoppingSource.uniform Bool).wordLaw {[]} = (3 : ℝ≥0∞)⁻¹ ∧
    (StoppingSource.uniform Bool).wordLaw {[false]} = (3 : ℝ≥0∞)⁻¹ ^ 2 ∧
    (MarkovSource.uniform Bool).wordLaw (wordCylinder [false]) = (2 : ℝ≥0∞)⁻¹ := by
  simp [StoppingSource.uniform_wordMass, MarkovSource.wordLaw_cylinder,
    MarkovSource.prefixMass, pathMass, MarkovSource.uniform]
  norm_num

private noncomputable def stopNow : StoppingSource Bool Unit where
  initial := some ()
  row _ := PMF.pure none
  reachesStop s := ⟨s, .refl, by simp⟩

private def emptyOnly : WeightedNFA Bool Unit where
  start := Set.univ
  accept := Set.univ
  step _ _ := ∅
  weight _ _ _ _ := 0

/-- Stopping immediately gives an accepted empty word. The CDF includes its atom at zero. -/
private theorem evaluate_empty :
    (emptyOnly.markovEvaluation (.inl stopNow)).1 = 0 ∧
    (emptyOnly.markovEvaluation (.inl stopNow)).2 0 = 1 := by
  have law : stopNow.wordLaw = Measure.dirac [] := by
    apply Measure.ext_of_singleton
    intro w
    cases w <;> simp [StoppingSource.wordMass, stopNow, pathMass]
  have val : emptyOnly.sumValue [] = 0 := by
    apply le_antisymm
    · let r : emptyOnly.FiniteRun [] := ⟨(), (), trivial, trivial, .nil ()⟩
      exact (iInf_le (fun p : emptyOnly.FiniteRun [] => ((emptyOnly.pathSum p.path : ℝ) : EReal))
        r).trans (by simp [r])
    · apply le_iInf
      rintro ⟨s, t, _, _, p⟩
      cases p
      simp
  simp [WeightedNFA.markovEvaluation, law, signedMean, wordCDF, val]

/-- The very same machine has no infinite run, so no finite threshold captures any mass. -/
private theorem evaluate_no_run (x : ℝ) :
    (emptyOnly.markovEvaluation (.inr (MarkovSource.uniform Bool))).2 x = 0 := by
  have val (w : ℕ → Bool) : emptyOnly.limAvgValue w = ⊤ := by
    rw [WeightedNFA.limAvgValue_eq_top_iff]
    rintro ⟨r⟩
    exact r.follows 0
  simp [WeightedNFA.markovEvaluation, wordCDF, funext val]

private theorem missing_zero_vs_positive :
    fork.sumValue [true] = ⊤ ∧ stopNow.wordMass [true] = 0 ∧
    0 < (StoppingSource.uniform Bool).wordMass [true] := by
  refine ⟨blocked_letter, ?_, ?_⟩
  · simp [stopNow, StoppingSource.wordMass, pathMass]
  · rw [StoppingSource.uniform_wordMass]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))

/-- Genuine extended expectation: the same rejected word changes the result only when charged. -/
private theorem missing_mass_expectations :
    signedMean (Measure.dirac [false]) fork.sumValue = ((-2 : ℝ) : EReal) ∧
    signedMean (Measure.dirac [true]) fork.sumValue = ⊤ := by
  constructor
  · apply signedMean_eq_of_ae_const
    simpa [ae_dirac_eq] using fork_minimum.2
  · simp [signedMean, blocked_letter]

/-- Distinct hidden destinations with the same first letter carry different futures. -/
private noncomputable def hidden : MarkovSource Bool (Option Bool) where
  initial := none
  row
    | none => PMF.ofFintype
        (fun e => if e.1 = false ∧ e.2 ≠ none then (2 : ℝ≥0∞)⁻¹ else 0) (by
          rw [Fintype.sum_prod_type]
          simp [Fintype.sum_option, ← two_mul,
            ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)])
    | some b => PMF.pure (b, some b)

private instance : MeasurableSpace (Option Bool) := ⊤
private instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ => trivial⟩

private theorem hidden_destinations : hidden.wordLaw (wordCylinder [false]) = 1 ∧
    hidden.wordLaw (wordCylinder [false, true]) = (2 : ℝ≥0∞)⁻¹ := by
  simp [MarkovSource.wordLaw_cylinder, MarkovSource.prefixMass, pathMass, hidden,
    Fintype.sum_option, ← two_mul,
    ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]

/-- Distance to the nearer end of each dyadic interval. The increments are signed edge
weights; the cumulative sum returns to zero at powers of two and rises between them. -/
private def tent (n : ℕ) : ℕ := min (n - 2 ^ Nat.log 2 n) (2 ^ (Nat.log 2 n + 1) - n)

private def increments (i : ℕ) : ℚ := (tent (i + 1) : ℚ) - tent i

private theorem cum_tent (n : ℕ) : (∑ i ∈ Finset.range n, (increments i : ℝ)) = tent n := by
  induction n with
  | zero => simp [tent]
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast [increments]; ring

private theorem tent_valley (k : ℕ) : tent (2 ^ k) = 0 := by
  simp [tent, Nat.log_pow (by decide : 1 < 2)]

private theorem tent_peak (k : ℕ) : tent (3 * 2 ^ k) = 2 ^ k := by
  have h : Nat.log 2 (3 * 2 ^ k) = k + 1 := by
    have hp : 0 < 2 ^ k := by positivity
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> simp only [pow_succ] <;> omega
  simp only [tent, h, pow_succ]
  omega

private theorem upper_not_lower :
    1 / 3 ≤ WeightedNFA.upperMean increments ∧
      liminf (WeightedNFA.prefixMean increments) atTop ≤ 0 := by
  have form (n : ℕ) : WeightedNFA.prefixMean increments n = (tent (n+1) : ℝ) / (n+1) := by
    rw [WeightedNFA.prefixMean, cum_tent]
  have hb (n : ℕ) : WeightedNFA.prefixMean increments n ∈ Set.Icc 0 1 := by
    rw [form]
    have ht : tent (n+1) ≤ n+1 := (min_le_left ..).trans (Nat.sub_le ..)
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast ht
  have lower := Eventually.of_forall (f := atTop) fun n => (hb n).1
  have upper := Eventually.of_forall (f := atTop) fun n => (hb n).2
  constructor
  · unfold WeightedNFA.upperMean
    apply le_limsup_of_frequently_le (u := WeightedNFA.prefixMean increments) (f := atTop) _
      ⟨1, upper⟩
    rw [frequently_atTop]
    intro N
    let p := 2 ^ (N + 1)
    have hp : N + 1 ≤ p := Nat.lt_two_pow_self.le
    refine ⟨3 * p - 1, by omega, ?_⟩
    rw [form, show 3 * p - 1 + 1 = 3 * p by omega, tent_peak]
    have he : ((3 * p - 1 : ℕ) : ℝ) + 1 = 3 * (p : ℝ) := by exact_mod_cast (by omega :
      3 * p - 1 + 1 = 3 * p)
    rw [he, le_div_iff₀ (by positivity)]
    dsimp [p]
    push_cast
    ring_nf
    exact le_rfl
  · apply liminf_le_of_frequently_le (u := WeightedNFA.prefixMean increments) (f := atTop) _
      ⟨0, lower⟩
    rw [frequently_atTop]
    intro N
    have hp := Nat.lt_two_pow_self (n := N + 1)
    refine ⟨2 ^ (N+1) - 1, by omega, ?_⟩
    rw [form, show 2 ^ (N+1) - 1 + 1 = 2 ^ (N+1) by omega, tent_valley]
    simp

end WordProbabilityTest
