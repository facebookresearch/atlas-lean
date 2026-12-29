/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.RunAndTumble
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.NormNum

/-!
# Tests for one-dimensional run-and-tumble motion

Use a genuine positive-rate Poisson clock and deterministic initial orientation `-1`. On
an outcome where the interarrivals all equal one, the orientation changes sign at the
first arrival and returns to its initial sign at the second.
-/

set_option autoImplicit false

namespace MathlibExtTest.Probability.Process.RunAndTumble

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Interval

local instance : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

private noncomputable def law : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure 2)

private theorem coord_hasLaw (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (expMeasure (2 : ℝ)) law :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

private theorem coord_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) law :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id

private noncomputable def particle : RunAndTumble law where
  probability := (coord_hasLaw 0).isProbabilityMeasure
  speed := 3
  speed_pos := by norm_num
  rate := 2
  rate_pos := by norm_num
  start := 5
  initial := fun _ => -1
  measurable_initial := measurable_const
  initial_sign := fun _ => Or.inl rfl
  count := PoissonProcess.count (fun i ω => ω i)
  poisson_count := PoissonProcess.isPoissonProcess_count (by norm_num) coord_hasLaw coord_indep
  independent_initial := by
    let _ : IsProbabilityMeasure law := (coord_hasLaw 0).isProbabilityMeasure
    exact indepFun_const_left _ _

example (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω (i : Fin n) => particle.count (t i.succ) ω - particle.count (t i.castSucc) ω)
      (Measure.pi fun i => poissonMeasure (particle.rate * (t i.succ - t i.castSucc))) law := by
  let count := PoissonProcess.count (fun (i : ℕ) (ω : ℕ → ℝ) => ω i)
  change HasLaw (fun ω (i : Fin n) => count (t i.succ) ω - count (t i.castSucc) ω)
    (Measure.pi fun i => poissonMeasure (2 * (t i.succ - t i.castSucc))) law
  exact PoissonProcess.hasLaw_count_increments (by norm_num : (0 : ℝ≥0) < 2)
    coord_hasLaw coord_indep n t ht

private def ones (_ : ℕ) : ℝ := 1

private theorem count_ones (t : ℝ≥0) (k : ℕ) (hl : (k : ℝ) ≤ t)
    (hu : (t : ℝ) < (k : ℝ) + 1) : particle.count t ones = k := by
  change ( {n : ℕ | PoissonProcess.arrivalTime (fun i (ω : ℕ → ℝ) => ω i) (n + 1) ones ≤
    (t : ℝ)} ).ncard = k
  have he : {n : ℕ | PoissonProcess.arrivalTime (fun i (ω : ℕ → ℝ) => ω i) (n + 1) ones ≤
      (t : ℝ)} = Iio k := by
    ext n
    simp only [mem_ofPred_eq, mem_Iio, PoissonProcess.arrivalTime, ones, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    constructor
    · intro hn
      by_contra hnk
      have hh : (k : ℝ) + 1 ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_gt hnk)
      exact (not_le_of_gt hu) (hh.trans hn)
    · intro hn
      exact ((show (↑(n + 1) : ℝ) ≤ (k : ℝ) by exact_mod_cast hn)).trans hl
  rw [he]
  simp

example : particle.orientation (3 / 2) ones = 1 := by
  have h := count_ones (3 / 2) 1 (by norm_num) (by norm_num)
  rw [RunAndTumble.orientation, h]
  norm_num [particle]

example : particle.orientation (5 / 2) ones = -1 := by
  have h := count_ones (5 / 2) 2 (by norm_num) (by norm_num)
  rw [RunAndTumble.orientation, h]
  norm_num [particle]

example : particle.position 0 ones = 5 := particle.position_zero _

-- Before the first reversal the particle moves left at speed three from position five.
example : particle.position (1 / 2) ones = 7 / 2 := by
  let t : ℝ≥0 := 1 / 2
  have ht : (t : ℝ) = 1 / 2 := by norm_num [t]
  have he : (∫ s in (0 : ℝ)..(t : ℝ), particle.orientation s.toNNReal ones) =
      ∫ _s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hlt : ((s.toNNReal : ℝ≥0) : ℝ) < (0 : ℝ) + 1 := by
      rw [Real.coe_toNNReal _ hs.1]
      linarith [hs.2]
    have hz := count_ones s.toNNReal 0 (by norm_num) (by simpa only [Nat.cast_zero] using hlt)
    change particle.orientation s.toNNReal ones = (-1 : ℝ)
    rw [RunAndTumble.orientation, hz]
    norm_num [particle]
  change particle.position t ones = _
  rw [RunAndTumble.position, he, ht]
  norm_num [particle, intervalIntegral.integral_const]

example : ∀ᵐ ω ∂law, Continuous (fun t => particle.position t ω) :=
  particle.ae_continuous_position

end MathlibExtTest.Probability.Process.RunAndTumble
