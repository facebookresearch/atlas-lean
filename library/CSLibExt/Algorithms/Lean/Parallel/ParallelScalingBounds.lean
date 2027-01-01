/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.ParallelPerformance
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-! # Scaling protocols and the exclusion of superlinear speedup -/

namespace Cslib.Algorithms.Lean.Parallel.ParallelTiming

/-- **Speedup and strong efficiency bounds.** For a positive timing table, a positive processor
count `p` and a serial fraction `s` in `[0, 1]`, either Amdahl's fixed-size timing equation or
Gustafson's scaled-task timing equation implies speedup at most `p` and strong efficiency
at most one. In the latter equation, `s` is measured on the parallel run and `n` is the
total size of the scaled task in both runs. The bounds are derived here. Only `0 ≤ s` is
needed for the proof, while `s ≤ 1` is part of the interpretation as a fraction.

Source: J. L. Gustafson, *Reevaluating Amdahl's law*, Communications of the ACM 31(5)
(1988), 532–533, author's web edition, paragraphs 2 and 5 (not read; unverified). -/
public theorem speedup_scaling_protocols (T : ParallelTiming) (n : ℕ) (p : ℕ+) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (T.elapsed n p = T.elapsed n 1 * (s + (1 - s) / (p : ℕ)) ∨
        T.elapsed n 1 = T.elapsed n p * (s + (p : ℕ) * (1 - s))) →
      T.speedup n p ≤ (p : ℕ) ∧ T.strongEfficiency n p ≤ 1 := by
  intro s hs model
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.pos
  have h₁ : (1 : ℝ) ≤ (p : ℕ) := Nat.one_le_cast.mpr p.pos
  have hserial := mul_nonneg (sub_nonneg.mpr h₁) hs.1
  have bound : T.speedup n p ≤ (p : ℕ) := by
    rw [speedup, div_le_iff₀ (T.elapsed_pos n p)]
    rcases model with h | h
    · have hshare : (1 : ℝ) ≤ (p : ℕ) * (s + (1 - s) / (p : ℕ)) := by
        rw [mul_add, mul_div_cancel₀ _ hp.ne']
        linarith only [hserial]
      rw [h, mul_left_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hshare (T.elapsed_pos n 1).le
    · have hshare : s + (p : ℕ) * (1 - s) ≤ (p : ℕ) := by linarith only [hserial]
      rw [h, mul_comm _ (T.elapsed n p)]
      exact mul_le_mul_of_nonneg_left hshare (T.elapsed_pos n p).le
  exact ⟨bound, (div_le_one hp).mpr bound⟩

end Cslib.Algorithms.Lean.Parallel.ParallelTiming
