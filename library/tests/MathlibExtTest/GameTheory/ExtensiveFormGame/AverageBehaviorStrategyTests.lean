/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.AverageBehaviorStrategy

/-!
# Tests for the realization-weighted average behavior strategy

The examples hold in every finite extensive-form game:

* with no rounds the average strategy is the fallback; this example assumes nothing;
* when every round plays the same profile $\sigma$ and the own reach weights of $I$ do not sum to
  zero, the average strategy plays $\sigma_i(I)$ at $I$; this example assumes that the weights do
  not sum to zero.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.AverageBehaviorStrategy

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι]

/-- With no rounds the average strategy is the fallback. The example assumes nothing. -/
example (t : ExtensiveFormGame ι I A) (i : ι) (σs : Fin 0 → ∀ j, BehaviorStrategy A j)
    (ν : BehaviorStrategy A i) (h : I i) : t.averageBehaviorStrategy i σs ν h = ν h :=
  t.averageBehaviorStrategy_of_sum_eq_zero i σs ν h (by simp)

/-- When every round plays the profile $\sigma$, the average strategy plays $\sigma_i(I)$ at $I$.
The example assumes that the own reach weights of $I$ do not sum to zero. -/
example (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ} (σ : ∀ j, BehaviorStrategy A j)
    (ν : BehaviorStrategy A i) (h : I i) (hw : ∑' _ : Fin T, t.infoSetOwnReach i σ h ≠ 0) :
    t.averageBehaviorStrategy i (fun _ : Fin T ↦ σ) ν h = σ i h := by
  simp only [averageBehaviorStrategy, hw, ↓reduceDIte]
  exact PMF.bind_const _ _

end MathlibExtTest.GameTheory.ExtensiveFormGame.AverageBehaviorStrategy
