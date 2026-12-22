/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.SmallSets

/-!
# Tests for small sets, petite sets and the Doeblin minorization condition

For the constant kernel `κ(x, ·) = ν` of a probability measure `ν`, every measurable set is small
with `m = 1` and `ε = 1`, the Doeblin condition holds, every measurable set is petite with the
weights concentrated at `1`, and any minorization constant on a nonempty set is at most `1`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal NNReal

namespace MathlibExtTest.SmallSets

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The constant kernel minorizes itself on every set, in one step and with `ε = 1`. -/
theorem const_isSmallSetWith (C : Set α) : IsSmallSetWith (Kernel.const α ν) C 1 1 ν := by
  intro x _ A _
  simp

/-- Every measurable set is small for the constant kernel of a probability measure. -/
example {C : Set α} (hC : MeasurableSet C) : IsSmallSet (Kernel.const α ν) C :=
  ⟨hC, 1, le_rfl, 1, one_pos, ν, inferInstance, const_isSmallSetWith ν C⟩

/-- The constant kernel of a probability measure satisfies the Doeblin minorization condition. -/
example : SatisfiesDoeblinMinorization (Kernel.const α ν) :=
  ⟨MeasurableSet.univ, 1, le_rfl, 1, one_pos, ν, inferInstance, const_isSmallSetWith ν _⟩

/-- Every measurable set is petite for the constant kernel, with all weight at `n = 1`. -/
example {C : Set α} (hC : MeasurableSet C) : IsPetiteSet (Kernel.const α ν) C := by
  refine ⟨hC, fun n => if n = 1 then 1 else 0, by simp, hasSum_ite_eq 1 1, 1, one_pos, ν,
    inferInstance, ?_⟩
  intro x _ A _
  rw [sampled, tsum_eq_single 1 fun n hn => by simp [hn]]
  simp

/-- On a nonempty set, a minorization constant of a Markov kernel is at most `1`. -/
example {C : Set α} {x : α} (hx : x ∈ C) {ε : ℝ≥0}
    (h : IsSmallSetWith (Kernel.const α ν) C 1 ε ν) : ε ≤ 1 :=
  h.le_one hx

/-- The identity kernel on `Bool` does not satisfy the Doeblin minorization condition: a
minorizing probability measure would give no mass to `{false}` (from the point `true`) and none to
`{true}` (from the point `false`). -/
example : ¬ SatisfiesDoeblinMinorization (Kernel.id : Kernel Bool Bool) := by
  rintro ⟨-, m, -, ε, hε, ν, hν, h⟩
  have hid : (Kernel.id : Kernel Bool Bool) ^ m = Kernel.id := one_pow m
  have h1 := h true trivial {false} (measurableSet_singleton _)
  have h2 := h false trivial {true} (measurableSet_singleton _)
  rw [hid, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)] at h1 h2
  simp only [Set.indicator, Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true,
    ite_false, Pi.one_apply] at h1 h2
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hf : ν {false} = 0 := by
    have := le_zero_iff.mp h1
    exact (mul_eq_zero.mp this).resolve_left hε'
  have ht : ν {true} = 0 := by
    have := le_zero_iff.mp h2
    exact (mul_eq_zero.mp this).resolve_left hε'
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b
    cases b <;> simp
  have := measure_univ (μ := ν)
  rw [huniv] at this
  have hle := measure_union_le (μ := ν) ({true} : Set Bool) {false}
  rw [this, ht, hf, add_zero] at hle
  exact absurd hle (by norm_num)

end MathlibExtTest.SmallSets
