/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.MarkovWordValueExpectation

/-!
# Tests for expectations of infinite-word values

* A one-state automaton that reads every letter with weight `-1` gives every infinite word the
  value `-1`. Under the uniform one-state Markov source, the negative part of the value then has
  integral exactly `1`, so the finite bound of `limAvg_negativePart_lt_top` can be positive.
-/

namespace CSLibExtTest.Probability.MarkovWordValueExpectation

open MeasureTheory Cslib.Automata.WordProbability
open scoped ENNReal

/-- One state, every letter enabled with weight `-1`, every state initial and accepting. -/
private def negOne : WeightedNFA Bool Unit where
  start := Set.univ
  accept := Set.univ
  step _ _ := Set.univ
  weight _ _ _ _ := -1

private theorem negOne_limAvgValue (w : ℕ → Bool) :
    negOne.limAvgValue w = (((-1 : ℚ) : ℝ) : EReal) := by
  have hb : ∀ s a t (h : t ∈ negOne.step s a), negOne.weight s a t h ∈ Set.Icc (-1 : ℚ) (-1) :=
    fun _ _ _ _ => ⟨le_rfl, le_rfl⟩
  exact le_antisymm
    (negOne.limAvgValue_le (-1) (-1) hb w ⟨fun _ => (), Set.mem_univ _, fun _ => Set.mem_univ _⟩)
    (negOne.le_limAvgValue (-1) (-1) hb w)

example : (∫⁻ w, (-(negOne.limAvgValue w)).toENNReal
    ∂(MarkovSource.uniform Bool).wordLaw.completion) < ⊤ :=
  limAvg_negativePart_lt_top negOne (MarkovSource.uniform Bool)

example : (∫⁻ w, (-(negOne.limAvgValue w)).toENNReal
    ∂(MarkovSource.uniform Bool).wordLaw.completion) = 1 := by
  have hμ : (MarkovSource.uniform Bool).wordLaw.completion Set.univ = 1 := by
    change (MarkovSource.uniform Bool).wordLaw Set.univ = 1
    simp
  have hconst : ∀ w : ℕ → Bool, (-(negOne.limAvgValue w)).toENNReal = 1 := fun w => by
    rw [negOne_limAvgValue]
    norm_num
    rw [← EReal.coe_one, EReal.real_coe_toENNReal, ENNReal.ofReal_one]
  calc (∫⁻ w, (-(negOne.limAvgValue w)).toENNReal
        ∂(MarkovSource.uniform Bool).wordLaw.completion)
      = ∫⁻ _, (1 : ℝ≥0∞) ∂(MarkovSource.uniform Bool).wordLaw.completion :=
        lintegral_congr fun w => hconst w
    _ = 1 := by rw [lintegral_const, hμ, mul_one]

end CSLibExtTest.Probability.MarkovWordValueExpectation
