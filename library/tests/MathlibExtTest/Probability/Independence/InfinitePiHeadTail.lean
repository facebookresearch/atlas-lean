/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.InfinitePiHeadTail
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the head and the tail of an i.i.d. sequence

For i.i.d. fair coin flips, the probability that the first flip is heads and every later
flip is heads is the product of the head's probability and the probability of the event for
the whole sequence, as `Measure.infinitePi_map_head_tail` gives.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExtTest.Probability.Independence.InfinitePiHeadTail

/-- A fair coin as a probability measure on `Bool`. -/
noncomputable def coin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- The event that the first flip is heads and the tail lies in `A` has probability
`P(heads) · P(A)`. -/
example (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ℕ => coin) {f | f 0 = true ∧ (fun i => f (i + 1)) ∈ A} =
      coin {true} * (Measure.infinitePi fun _ : ℕ => coin) A := by
  have hmeas : Measurable fun f : ℕ → Bool => (f 0, fun i => f (i + 1)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (i + 1))
  have h := congrArg (fun ν => ν ({true} ×ˢ A)) (Measure.infinitePi_map_head_tail coin)
  simp only at h
  rw [Measure.map_apply hmeas ((measurableSet_singleton true).prod hA), Measure.prod_prod] at h
  rw [← h]
  rfl

end MathlibExtTest.Probability.Independence.InfinitePiHeadTail
