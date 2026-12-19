/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.StoppingSourceTermination

/-!
# Tests for the termination of stopping sources

* A two-state source that never stops at its first step: its only complete word has mass one, and
  its word law is a probability measure, both in the wanted form and for the coarsest
  σ-algebra on words, which has no measurable singletons.
-/

namespace CSLibExtTest.Probability.StoppingSourceTermination

open MeasureTheory Cslib.Automata.WordProbability
open scoped ENNReal

/-- From `false` emit the letter and move to `true` with certainty; from `true` stop with
certainty. The initial state `false` has no chance of stopping at once. -/
noncomputable def twoStep : StoppingSource Unit Bool where
  initial := some false
  row s := if s then PMF.pure none else PMF.pure (some ((), true))
  reachesStop s := by
    refine ⟨true, ?_, by simp⟩
    cases s
    · exact Relation.ReflTransGen.single ⟨(), by simp⟩
    · exact Relation.ReflTransGen.refl

example : twoStep.row false none = 0 := by simp [twoStep]

example : twoStep.wordMass [()] = 1 := by
  simp [twoStep, StoppingSource.wordMass, pathMass, PMF.pure_apply]

example [MeasurableSpace (List Unit)] [MeasurableSingletonClass (List Unit)] :
    IsProbabilityMeasure twoStep.wordLaw :=
  stopping_probability twoStep

example : @IsProbabilityMeasure (List Unit) ⊥ (@StoppingSource.wordLaw _ _ _ _ twoStep ⊥) :=
  @StoppingSource.isProbabilityMeasure_wordLaw _ _ _ _ twoStep ⊥

end CSLibExtTest.Probability.StoppingSourceTermination
