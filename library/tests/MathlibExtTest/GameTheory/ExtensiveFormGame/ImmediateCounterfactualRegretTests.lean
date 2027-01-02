/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.ImmediateCounterfactualRegret

/-!
# Tests for the immediate counterfactual regret

The examples hold in every finite extensive-form game with finite action sets:

* with no rounds, the immediate counterfactual regret is $0$; this example assumes a nonempty
  action set at the information set;
* an action that every profile already plays with certainty at $I$ has cumulative counterfactual
  regret $0$; this example assumes that $\sigma^t_i(I)$ is the point mass at $a$ for every round;
* when every round has zero counterfactual reach at $I$, every cumulative counterfactual regret at
  $I$ is $0$; this example assumes that zero reach.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.ImmediateCounterfactualRegret

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι] [∀ i, DecidableEq (I i)]
  [∀ i h, Fintype (A i h)]

/-- With no rounds the immediate counterfactual regret is $0$. The example assumes a nonempty
action set at the information set. -/
example (t : ExtensiveFormGame ι I A) (i : ι) (σs : Fin 0 → ∀ j, BehaviorStrategy A j) (h : I i)
    [Nonempty (A i h)] : t.immediateCounterfactualRegret i σs h = 0 := by
  simp [immediateCounterfactualRegret]

/-- An action already played with certainty at $I$ in every round has cumulative counterfactual
regret $0$. The example assumes that $\sigma^t_i(I)$ is the point mass at $a$ for every round. -/
example (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (h : I i) (a : A i h) (hpure : ∀ s, σs s i h = PMF.pure a) :
    t.cumulativeCounterfactualRegret i σs h a = 0 := by
  refine sum_eq_zero fun s _ ↦ ?_
  rw [← hpure s, Function.update_eq_self, Function.update_eq_self, sub_self]

/-- When every round has zero counterfactual reach at $I$, every cumulative counterfactual regret
at $I$ is $0$. The example assumes that zero reach. -/
example (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (h : I i) (a : A i h) (h0 : ∀ s, t.counterfactualReach i (σs s) h = 0) :
    t.cumulativeCounterfactualRegret i σs h a = 0 := by
  rw [cumulativeCounterfactualRegret_eq_sum_filter]
  simp [h0]

end MathlibExtTest.GameTheory.ExtensiveFormGame.ImmediateCounterfactualRegret
