/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.StatisticalMechanics.FeynmanKacChordCurrents

/-! # Endpoint and initial-law tests for the chord-current formula -/

open Filter MeasureTheory ProbabilityTheory WantedExt.StatisticalMechanics
open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
open scoped NNReal

namespace DomainsTest.StatisticalMechanics.FeynmanKacChordCurrents

variable {Ω ι : Type*} [DecidableEq Ω] (M : SchnakenbergNetwork Ω ι)

-- A single jump in the chord direction at the final endpoint is counted, not discarded.
example (l : ι) (hne : (M.chord l).1 ≠ (M.chord l).2) (t : ℝ≥0) (ht : 0 < t) :
    chordCurrent M l t (fun s => if s < t then (M.chord l).1 else (M.chord l).2) = 1 := by
  apply Tendsto.limUnder_eq
  apply EventuallyEq.tendsto
  refine Eventually.of_forall fun n => ?_
  have hlt (k : ℕ) (hk : k ≤ n) : t * k / (n + 1 : ℝ≥0) < t := by
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_of_le hk) ht
  have hlast : t * (n + 1 : ℝ≥0) / (n + 1 : ℝ≥0) = t :=
    mul_div_cancel_right₀ _ (by positivity)
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [hlt n le_rfl, hlast, SchnakenbergNetwork.increment]
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have hs := hlt (k + 1) hk'
    push_cast at hs
    have h : M.chord l ≠ ((M.chord l).1, (M.chord l).1) :=
      fun he => hne (congrArg Prod.snd he).symm
    simp [hlt k hk'.le, hs, SchnakenbergNetwork.increment, h]

example (l : ι) (hne : (M.chord l).1 ≠ (M.chord l).2) (x : ℝ≥0 → Ω) :
    chordCurrent M l 0 x = 0 := by
  have h : M.chord l ≠ (x 0, x 0) := fun he => hne (by rw [he])
  apply Tendsto.limUnder_eq
  simp only [zero_mul, zero_div, SchnakenbergNetwork.increment, ite_eq_right h,
    Finset.sum_const_zero]
  exact tendsto_const_nhds

variable [Fintype Ω] [Nonempty Ω] [Fintype ι] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

-- A deterministic start selects a column, with no invariant-law hypothesis.
example (hM : M.Valid) (Q : Matrix Ω Ω ℝ) (hQ : IsRateMatrix Q)
    (hW : ∀ i j, i ≠ j → Q i j = M.W i j) (i : Ω) (lam : ι → ℝ) (t : ℝ≥0) :
    (∫ x, Real.exp (-∑ l, lam l * chordCurrent M l t x)
      ∂ctmcPathMeasure hQ (fun j => if j = i then 1 else 0)) =
      ∑ j, NormedSpace.exp ((t : ℝ) • M.tilted lam) j i := by
  simpa [← Finset.mul_sum] using (feynmanKac_chordCurrents M hM Q hQ hW
    (fun j => if j = i then 1 else 0) (by intro j; split <;> simp) (by simp) lam t).2

#print axioms WantedExt.StatisticalMechanics.feynmanKac_chordCurrents

end DomainsTest.StatisticalMechanics.FeynmanKacChordCurrents
