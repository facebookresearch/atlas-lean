/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.ExtremalFlagPersistence

open MathlibExt.Topology.TDA WantedExt.Topology.TDA

-- At the lower endpoint the balanced graph has an empty part.
example : flagBettiOne (balancedFlagGraph 1) = 0 :=
  (extremalFlagBettiOne_and_ripsOnePairCount 1 (by decide)).2.1

-- On five vertices the parts have unequal sizes; K₂,₃ realizes the bound of two.
example (G : SimpleGraph (Fin 5)) :
    flagBettiOne G ≤ 2 ∧ flagBettiOne (balancedFlagGraph 5) = 2 := by
  obtain ⟨upper, sharp, _⟩ := extremalFlagBettiOne_and_ripsOnePairCount 5 (by decide)
  exact ⟨upper G, sharp⟩

-- There is only one unordered pair, so no hypothesis on distances is needed for two points.
example (d : ℕ) (p : Fin 2 ↪ EuclideanSpace ℝ (Fin d)) : ripsOnePairCount p = 0 := by
  have hd : Set.InjOn (fun e : Fin 2 × Fin 2 ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2} := by
    rintro ⟨a, b⟩ (hab : a < b) ⟨i, j⟩ (hij : i < j) _
    exact Prod.ext (show a = i by omega) (show b = j by omega)
  have h : (ripsOnePairCount p : ℤ) ≤ 0 :=
    (extremalFlagBettiOne_and_ripsOnePairCount 2 (by decide)).2.2 d p hd
  omega

-- Four points are the first size for which the bound permits a positive-length bar.
example {d : ℕ} (p : Fin 4 ↪ EuclideanSpace ℝ (Fin d))
    (hd : Set.InjOn (fun e : Fin 4 × Fin 4 ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2}) :
    ripsOnePairCount p ≤ 1 := by
  have h : (ripsOnePairCount p : ℤ) ≤ 1 :=
    (extremalFlagBettiOne_and_ripsOnePairCount 4 (by decide)).2.2 d p hd
  exact_mod_cast h
