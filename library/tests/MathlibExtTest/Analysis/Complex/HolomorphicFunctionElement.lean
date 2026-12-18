/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HolomorphicFunctionElement
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Tests for holomorphic function elements
-/

open MetaMathlibExt Metric

namespace MathlibExtTest.HolomorphicFunctionElement

-- Containment allows equality, and the disc need not be centred at zero.
lemma identity_on_disc (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsHolomorphicFunctionElement (ball c r) (ball c r) (fun z => z.val) :=
  ⟨isOpen_ball, Set.Subset.rfl, ⟨c, r, hr, rfl⟩, id, differentiableOn_id, fun _ => rfl⟩

-- Differentiability on the empty set alone would hold vacuously.
lemma not_empty_disc (U : Set ℂ) (f : (∅ : Set ℂ) → ℂ) :
    ¬ IsHolomorphicFunctionElement U ∅ f := by
  rintro ⟨_, _, ⟨c, r, hr, heq⟩, _⟩
  have h : c ∈ (∅ : Set ℂ) := heq.symm ▸ mem_ball_self hr
  exact h

end MathlibExtTest.HolomorphicFunctionElement
