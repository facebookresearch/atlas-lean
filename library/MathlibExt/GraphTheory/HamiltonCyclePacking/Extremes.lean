/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Law

import Mathlib.Tactic

/-!
# The packing probability
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph MeasureTheory Measure unitInterval ProbabilityTheory Filter Topology

open Classical in
/-- The probability that `G(n, p)` contains `⌊δ / 2⌋` pairwise edge-disjoint Hamiltonian spanning
subgraphs, where `δ` is its minimum degree. -/
noncomputable def packProb (n : ℕ) (p : I) : ℝ :=
  (binomialRandom (Fin n) p).real {G | HasHamPacking G (G.minDegree / 2)}

/-- If `B` has probability at most `ε` and every graph outside `B` admits the required packing,
then `packProb n p ≥ 1 - ε`. -/
theorem le_packProb_of_compl {n : ℕ} {p : I} {ε : ℝ} (B : Set (SimpleGraph (Fin n)))
    (hB : (binomialRandom (Fin n) p).real B ≤ ε)
    (h : ∀ G : SimpleGraph (Fin n), G ∉ B → ∀ [DecidableRel G.Adj],
      HasHamPacking G (G.minDegree / 2)) : 1 - ε ≤ packProb n p := by
  classical
  have h1 : (binomialRandom (Fin n) p).real Bᶜ = 1 - (binomialRandom (Fin n) p).real B :=
    probReal_compl_eq_one_sub .of_discrete
  have h2 : (binomialRandom (Fin n) p).real Bᶜ ≤ packProb n p :=
    measureReal_mono fun G hG => h G hG
  linarith

/-- For every graph order and edge probability the packing probability is at most one. -/
theorem packProb_le_one (n : ℕ) (p : I) : packProb n p ≤ 1 := measureReal_le_one

end MathlibExt.GraphTheory.HamiltonCyclePacking
