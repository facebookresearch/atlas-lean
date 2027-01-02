/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.HyperbolicDecoding
import Mathlib.Tactic.NormNum

/-!
# Tests for hyperbolic decoding

Scaling from curvature $-1$ to $-4$ in the plane, and recovery of a quartet split from
four points given in spatial coordinates.
-/

namespace Cslib.Bioinformatics.Phylogenetics.NeighborJoining

open MathlibExt.Hyperbolic Finset

example : ∃ r : ℝ, IsLeast {t : ℝ | 0 ≤ t ∧ ∀ x y z w : Hyperboloid 2,
    dist x w + dist y z ≤ max (dist x y + dist z w) (dist x z + dist y w) + 2 * t} r ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ x y z w : Hyperboloid 2,
      dist x w / 2 + dist y z / 2 ≤
        max (dist x y / 2 + dist z w / 2) (dist x z / 2 + dist y w / 2) + 2 * t} (r / 2) := by
  obtain ⟨δ, h, _⟩ := hyperbolicEmbedding_neighborJoining.{0, 0}.1 2 le_rfl
  refine ⟨δ (-1), ?_, ?_⟩
  · simpa using (h (-1) (by norm_num)).1
  · obtain ⟨hmin, heq⟩ := h (-4) (by norm_num)
    rw [heq] at hmin
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [hs] using hmin

private noncomputable def quartetDist (u : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i j : Fin 4) : ℝ :=
  dist (Hyperboloid.ofSpace (u i)) (Hyperboloid.ofSpace (u j)) / 2

example (u : Fin 4 → EuclideanSpace ℝ (Fin 2)) {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {ι : Fin 4 → Fin 6} (hT : IsBinaryPhylogeneticTree G ι) (w : Sym2 (Fin 6) → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (t : Fin 4 → Fin 4 → ℝ)
    (ht : ∀ i j (p : G.Walk (ι i) (ι j)), p.IsPath → t i j = (p.edges.map w).sum)
    (herr : ∀ i j, i ≠ j → |quartetDist u i j - t i j| < 1 / 2)
    {S Dc C} (hrun : NJRun (quartetDist u) S Dc C) (hS : S.card ≤ 3) :
    ({0, 1} ∈ C ∨ univ \ {0, 1} ∈ C) ↔ ∃ a b, G.Adj a b ∧ a ∉ Set.range ι ∧
      b ∉ Set.range ι ∧ ∀ i, i ∈ ({0, 1} : Finset (Fin 4)) ↔
        (G.deleteEdges {s(a, b)}).Reachable (ι i) a := by
  apply hyperbolicEmbedding_neighborJoining.2 hT w (fun e he => zero_lt_one.trans_le (hw e he))
    t ht 1 hw (quartetDist u) _ _ herr hrun hS {0, 1}
  · intro i j
    simp only [quartetDist, dist_comm]
  · intro i
    simp [quartetDist]

end Cslib.Bioinformatics.Phylogenetics.NeighborJoining
