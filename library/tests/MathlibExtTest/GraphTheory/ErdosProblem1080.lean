/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ErdosProblem1080

open MathlibExt.GraphTheory.ErdosProblem1080Wanted

example : disprovedMain := mainPositive_refuted

example (c : ℝ) (hc : 0 < c) :
    ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V),
      IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ →
      G.edgeSet.ncard ≥ c * Fintype.card V →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 6 :=
  fun h ↦ mainPositive_refuted ⟨c, hc, h⟩
