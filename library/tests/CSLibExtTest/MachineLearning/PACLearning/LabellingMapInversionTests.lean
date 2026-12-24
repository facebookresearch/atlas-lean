/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.LabellingMapInversion

open Cslib.LabellingMapInversionWanted Cslib.MachineLearning.PACLearning MeasureTheory
open scoped ENNReal NNReal

-- A family with one key: the inverter that returns it never disagrees with an example, so the
-- deterministic conjunct, with `η = 0`, gives a learner with failure bound `(1 - ε)^m`.
example (n m : ℕ) (f : (Fin n → Bool) → Bool) (ε : ℝ≥0) :
    LearnsUniformExamples (m := m) (fun _ => f) {f} ε ((1 - ε) ^ m) := by
  have h := (labelling_map_inverter_learns_wanted n m (fun _ : Unit => f)
    (fun _ => PMF.pure ()) (PMF.pure ()) ε).2.2 (fun _ => ()) 0 (fun _ => rfl) ?_
  · simpa [Set.range_const] using h
  · intro K
    simp [inversionEventProbability]

-- With threshold `ε = 1` and at least one example, the truncated term `|κ| (1 - ε)^m` vanishes:
-- the first conjunct bounds the probability of error above `1` by the inconsistency
-- probability alone.
example {κ : Type*} [Fintype κ] (n m : ℕ) (F : κ → (Fin n → Bool) → Bool)
    (I : LabeledSample (Fin n → Bool) Bool (m + 1) → PMF κ) (ρ : PMF κ) :
    inversionEventProbability F I ρ (fun K _ K' =>
        (1 : ℝ≥0∞) < trueError (Measure.uniformOfFinset Finset.univ) (F K) (F K')) ≤
      inversionEventProbability F I ρ (fun K s K' => ∃ i, F K' (s i) ≠ F K (s i)) := by
  have h := (labelling_map_inverter_learns_wanted n (m + 1) F I ρ 1).1
  simpa using h
