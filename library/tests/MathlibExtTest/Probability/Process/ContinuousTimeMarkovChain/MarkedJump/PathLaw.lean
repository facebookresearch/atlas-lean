/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.PathLaw

/-!
# Tests for the law of a marked jump history

An explicit history with integer marks, and the law of a clock that ticks at rate `3` and records
nothing.
-/

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.PathLaw

open MeasureTheory ProbabilityTheory ProbabilityTheory.MarkedJump Filter

/-- A history whose waiting times are all `2`, and whose jump number `n` carries the mark `n`. -/
private def ticks : ℕ → ℝ × ℕ := fun n => (2, n)

private lemma jumpTime_ticks (n : ℕ) : jumpTime ticks n = 2 * n := by
  simp [jumpTime, ticks, mul_comm]

/-- The marks add up: from `10`, the states are `10`, `10`, `11` and `13`. -/
example : chain (· + ·) 10 ticks 0 = 10 ∧ chain (· + ·) 10 ticks 1 = 10 ∧
    chain (· + ·) 10 ticks 2 = 11 ∧ chain (· + ·) 10 ticks 3 = 13 := by
  simp [chain, ticks]

/-- There are two jumps by time `5`, and the state is that after two jumps. -/
example : jumpCount ticks 5 = 2 ∧ path (· + ·) 10 ticks 5 = 11 := by
  have hpos : ∀ n, 0 < (ticks n).1 := fun _ => two_pos
  have h1 : jumpTime ticks 2 ≤ 5 := by rw [jumpTime_ticks]; norm_num
  have h2 : (5 : ℝ) < jumpTime ticks (2 + 1) := by rw [jumpTime_ticks]; norm_num
  have hT : Tendsto (jumpTime ticks) atTop atTop := by
    simp_rw [funext jumpTime_ticks]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  refine ⟨(jumpCount_eq_iff_of_pos hpos hT (by norm_num) 2).mpr ⟨h1, h2⟩, ?_⟩
  rw [path_eq_chain _ _ hpos h1 h2]
  simp [chain, ticks]

/-- At a jump time the state is the state after the jump. -/
example : path (· + ·) 10 ticks 4 = 11 := by
  rw [path_eq_chain _ _ (fun _ => two_pos) (n := 2) (by rw [jumpTime_ticks]; norm_num)
    (by rw [jumpTime_ticks]; norm_num)]
  simp [chain, ticks]

/-- A history without a jump after time `0` has jump count `0`: the default value. -/
example : jumpCount (fun _ => ((0 : ℝ), ())) 1 = 0 :=
  (jumpCount_eq_iff _ _ _).mpr (Or.inr ⟨rfl, fun m => by simp [jumpTime]⟩)

/-- A history seen from time `1` jumps one time unit earlier. -/
example : jumpTime (delay 1 ticks) 3 = 5 := by
  rw [jumpTime_delay_succ, jumpTime_ticks]
  norm_num

/-- Two jumps of `ticks` followed by `ticks` itself. -/
example : jumpTime (splice 2 ticks ticks) 3 = 6 ∧ chain (· + ·) 0 (splice 2 ticks ticks) 4 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [jumpTime_splice_add ticks ticks 2 1, jumpTime_ticks, jumpTime_ticks]
    norm_num
  · rw [chain_splice_add _ _ ticks ticks 2 2]
    simp [chain, ticks]

/-- The clock that ticks at rate `3`, with a single state and a single mark. -/
private noncomputable abbrev clock : Kernel Unit (ℕ → ℝ × Unit) :=
  pathLaw (fun _ => 3) (fun _ => Measure.dirac ()) fun _ _ => ()

private lemma rate_pos : ∀ _ : Unit, (0 : ℝ) < 3 := fun _ => three_pos

example : IsMarkovKernel clock := isMarkovKernel_pathLaw rate_pos fun _ => measurable_const

/-- The first tick comes after time `2` with probability `exp (-6)`. -/
example : clock () {ω | 2 < (ω 0).1} = ENNReal.ofReal (Real.exp (-(3 * 2))) := by
  have := isMarkovKernel_pathLaw (m := fun _ : Unit => Measure.dirac ())
    (step := fun _ _ => ()) rate_pos fun _ => measurable_const
  have h := pathLaw_delay (m := fun _ : Unit => Measure.dirac ()) (step := fun _ _ => ())
    rate_pos (fun _ => measurable_const) () zero_le_two MeasurableSet.univ
  rw [measure_univ, mul_one] at h
  rw [← h]
  simp

/-- The ticks do not accumulate. -/
example : ∀ᵐ ω ∂clock (), Tendsto (jumpTime ω) atTop atTop := by
  refine ae_tendsto_jumpTime rate_pos (fun _ => measurable_const) (V := fun _ => 1) (θ := 3)
    three_pos (fun _ => ENNReal.one_ne_top) (fun _ => ?_) ()
  rw [lintegral_one, measure_univ, mul_one, ENNReal.ofReal_add zero_le_three zero_le_three,
    mul_add, mul_one]

/-- The second tick is almost surely not at time `1`. -/
example : clock () {ω | jumpTime ω 2 = 1} = 0 :=
  pathLaw_jumpTime_eq rate_pos (fun _ => measurable_const) () 1 1

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.PathLaw
