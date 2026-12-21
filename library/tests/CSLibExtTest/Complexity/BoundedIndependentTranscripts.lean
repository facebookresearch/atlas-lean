/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BoundedIndependentTranscripts
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

example {R : Type*} [Fintype R] (gen : R → Fin 4 → Bool)
    (T : StatMech.OSSS.DecisionTree (Fin 4)) (h : ∀ x, (T.queried x).card ≤ 2)
    (uniform : ∀ (J : Finset (Fin 4)) (v : Fin 4 → Bool), J.card ≤ 2 →
      (𝔼 r, if ∀ j ∈ J, gen r j = v j then (1:ℝ) else 0) =
        𝔼 x : Fin 4 → Bool, if ∀ j ∈ J, x j = v j then (1:ℝ) else 0) :=
  bounded_independent_transcripts gen T h 0 (fun J v le => by simp [uniform J v le])
