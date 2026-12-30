/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.ErdosProblem705

/-! # Consequence of the refutation for an arbitrary proposed threshold -/

open MathlibExt.GraphTheory.ErdosProblem705Wanted

/-- Every bound has a finite plane counterexample, without any assumption on nonedges. -/
example (k : ℕ) : ∃ (V : Finset (EuclideanSpace ℝ (Fin 2))) (G : SimpleGraph V),
    (∀ x y : V, G.Adj x y → dist x.val y.val = 1) ∧ (k : ℕ∞) ≤ G.egirth ∧
      3 < G.chromaticNumber := by
  by_contra! h
  apply ExistsGirthThreshold_refuted
  exact ⟨k, h⟩
