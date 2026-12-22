/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ThresholdRivalNoise
import Mathlib.Tactic

/-!
# An eight-bit boundary calculation

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.5, Problem 5.3(1), p. 160, asks for a general guarantee. The
following finite diagnostic at fixed crossover is calculated here.
-/

open Finset MeasureTheory ProbabilityTheory InformationTheory.ThresholdRivalNoise

namespace MathlibExtTest.ThresholdRivalNoise

/-- **Exact rival-entry probability for eight bits.** Send the zero word; the rival has
ones in positions zero and one. For independent flips of probability $1/4$, the rival enters
the closed ball of radius three with probability $44037/65536$. This is its entry probability,
not necessarily the whole failure probability for the sent word.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.5, Problem 5.3(1), p. 160, uses the closed radius. The eight-bit
instance and exact rational probability are verified here by summing the BSC mask weights. -/
public theorem eight_bits :
    let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let w (i : Fin 8) := decide (i.val < 2)
    (noise 8 p).real {z | hammingDist z w ≤ 3} = 44037 / 65536 := by
  intro p w
  let : IsProbabilityMeasure (noise 8 p) := by unfold noise; infer_instance
  let T := univ.filter fun z : Fin 8 → Bool ↦ hammingDist z w ≤ 3
  let g (b : Bool) : ℕ := if b then 1 else 3
  have hT : (T : Set (Fin 8 → Bool)) = {z | hammingDist z w ≤ 3} := by ext; simp [T]
  let μ := bernoulliMeasure true false p
  have hp (z : Fin 8 → Bool) : (noise 8 p).real {z} = ((∏ i, g (z i) : ℕ) : ℝ) / 65536 := by
    rw [Measure.real_def, noise, Measure.pi_singleton, ENNReal.toReal_prod]
    have hb (b : Bool) : μ.real {b} = g b / (4 : ℝ) := by
      cases b <;> norm_num [μ, bernoulliMeasure_real_apply, p, g]
    change (∏ i, μ.real {z i}) = _
    simp_rw [hb]; rw [prod_div_distrib]; norm_num
  rw [← hT, ← sum_measureReal_singleton, sum_congr rfl fun z _ ↦ hp z, ← sum_div, ← Nat.cast_sum]
  have hval : (∑ z ∈ T, ∏ i, g (z i)) = 44037 := by decide +kernel
  rw [hval]; norm_num

end MathlibExtTest.ThresholdRivalNoise
