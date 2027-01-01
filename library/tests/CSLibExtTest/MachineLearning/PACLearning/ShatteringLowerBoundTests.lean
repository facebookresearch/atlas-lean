/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.ShatteringLowerBound

/-!
# Tests for the shattering lower bound for PAC learning

The class of all binary classifiers on $\mathbb{N}$:

* it shatters the set $\{0, 1\}$, so every learner with one example has error at least $1/8$ on some
  realizable law with probability at least $1/7$, and none is a $(1/8, 1/7)$ PAC learner on the
  realizable laws;
* it has infinite VC dimension and is not PAC learnable over its realizable laws.

A uniform law on two labelled points is realizable by the class, and the uniform labelled law of the
empty set is the zero measure. Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.ShatteringLowerBoundTests

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal

-- The class of all binary classifiers shatters every set.
private theorem setShatters_univ (W : Set ℕ) : SetShatters (Set.univ : ConceptClass ℕ Bool) W :=
  fun W' hW' ↦ ⟨fun x ↦ @decide (x ∈ W') (Classical.propDecidable _), Set.mem_univ _, by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hW' h⟩⟩⟩

/-- Every learner with one example has, on some realizable law, error at least $1/8$ with
probability at least $1/7$. -/
example (A : Learner ℕ Bool 1) :
    ∃ D : Measure (ℕ × Bool), IsProbabilityMeasure D ∧
      D ∈ realizableFamily (Set.univ : ConceptClass ℕ Bool) ∧
      1 / 7 ≤ (Measure.pi fun _ : Fin 1 ↦ D) {S | 1 / 8 ≤ error D (A S)} :=
  shattering_lower_bound one_pos le_rfl (C := {0, 1}) rfl (setShatters_univ _) A

/-- No learner with one example is a $(1/8, 1/7)$ PAC learner on the realizable laws. -/
example : ¬ IsPACLearnerFor 1 ⟨1 / 8, by norm_num, by norm_num⟩ ⟨1 / 7, by norm_num, by norm_num⟩
    (Set.univ : ConceptClass ℕ Bool) (realizableFamily (Set.univ : ConceptClass ℕ Bool)) :=
  not_isPACLearnerFor_of_setShatters one_pos le_rfl (C := {0, 1}) rfl (setShatters_univ _)

/-- The class of all binary classifiers on the natural numbers is not PAC learnable over its
realizable laws. -/
example : ¬ IsPACLearnable (Set.univ : ConceptClass ℕ Bool)
    (realizableFamily (Set.univ : ConceptClass ℕ Bool)) :=
  not_isPACLearnable_of_not_hasFiniteVCDim fun h ↦ by
    obtain ⟨N, hN⟩ := hasFiniteVCDim_iff.1 h
    have := hN (Finset.range (N + 1)) (setShatters_univ _)
    simp at this

/-- On the empty set the uniform labelled law is the zero measure, and so is the uniform law on the
empty finite set. -/
example (f : ℕ → Bool) : uniformLabeled ∅ f = 0 ∧
    Measure.uniformOfFinset (∅ : Finset (ℕ × Bool)) = 0 := by
  simp [uniformLabeled, Measure.uniformOfFinset]

/-- The uniform law on two labelled points is realizable by the class of all binary classifiers. -/
example (f : ℕ → Bool) : uniformLabeled ({0, 1} : Finset ℕ) f ∈
    realizableFamily (Set.univ : ConceptClass ℕ Bool) :=
  uniformLabeled_mem_realizableFamily (setShatters_univ _) f

end CSLibExtTest.MachineLearning.ShatteringLowerBoundTests
