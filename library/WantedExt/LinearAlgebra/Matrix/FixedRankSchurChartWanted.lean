/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-! # Schur coordinates for the fixed-rank locus -/

open Matrix Matrix.RankManifold
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace WantedExt.LinearAlgebra.Matrix.FixedRankSchurChartWanted

/-- Let `F` be a real `n × r` matrix of rank `k`, with `n, r ≥ 1`. There are permutations of
its rows and columns for which the leading `k × k` block is invertible. The matrices `G` whose
blocks `A, B, C, D` in this order have `A` invertible form an open neighbourhood of `F`. There
`rank G = k + rank (D - C A⁻¹ B)`, and rank at most `k`, rank exactly `k` and `D = C A⁻¹ B`
are equivalent. The graph map on the open set of triples `(A, B, C)` with invertible `A` is
smooth. Its parameter space has dimension `k(n+r-k)`. Near `F` the loci of rank at most `k`
and rank exactly `k` coincide and, in linear coordinates `ℝ^(k(n+r-k)) × ℝ^((n-k)(r-k))`,
form the graph of a smooth map on an open set: a smooth embedded submanifold of dimension
`k(n+r-k)`. Its normal space at `F` (matrices `Y` with `Fᵀ Y = 0`
and `Y Fᵀ = 0`) has dimension `(n-k)(r-k)`. This includes the empty leading
block for `k = 0` and an empty row or column block for full rank.

Near any real rank-one `2 × 2` matrix, the rank-one locus is the hypersurface `det G = 0`,
of dimension three and codimension one.

The block criterion is `Matrix.rank_fromBlocks_of_isUnit_det` and
`Matrix.rank_fromBlocks_eq_card_iff`. `Matrix.RankManifold.exists_localGraph` gives the smooth
local graph in unspecified linear coordinates; here the coordinates must be the indicated blocks.
`Matrix.RankManifold.finrank_normalSpace_tangentSpace_two_two_one` gives the dimensions in the
example, not the local determinant equation. -/
public theorem_wanted fixedRankSchurChart :
    (∀ n r k : ℕ, 0 < n → 0 < r → ∀ F : Matrix (Fin n) (Fin r) ℝ, F.rank = k →
      let d := k * (Fintype.card (Fin n) + Fintype.card (Fin r) - k)
      let c := (Fintype.card (Fin n) - k) * (Fintype.card (Fin r) - k)
      (∃ (e : Matrix (Fin n) (Fin r) ℝ ≃L[ℝ]
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin c))
          (U : Set (EuclideanSpace ℝ (Fin d)))
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c)),
        IsOpen U ∧ (e F).1 ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
        ∃ V ∈ 𝓝 F, V ∩ {M | M.rank ≤ k} = V ∩ {M | M.rank = k} ∧
          V ∩ {M | M.rank = k} = V ∩ e ⁻¹' {p | p.1 ∈ U ∧ p.2 = g p.1}) ∧
      let P := Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin (r - k)) ℝ ×
        Matrix (Fin (n - k)) (Fin k) ℝ
      let V := {p : P | IsUnit p.1.det}
      IsOpen V ∧ ContDiffOn ℝ ∞ (fun p : P => p.2.2 * p.1⁻¹ * p.2.1) V ∧
      Module.finrank ℝ P = k * (n + r - k) ∧
      Module.finrank ℝ (normalSpace F) = (n - k) * (r - k) ∧
      ∃ (e : Fin n ≃ Fin k ⊕ Fin (n - k)) (f : Fin r ≃ Fin k ⊕ Fin (r - k)),
        let U := {G : Matrix (Fin n) (Fin r) ℝ | IsUnit (reindex e f G).toBlocks₁₁.det}
        IsOpen U ∧ F ∈ U ∧ ∀ G ∈ U,
          let M := reindex e f G
          let S := M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂
          G.rank = k + S.rank ∧ (G.rank ≤ k ↔ G.rank = k) ∧ (G.rank = k ↔ S = 0)) ∧
    ∀ F : Matrix (Fin 2) (Fin 2) ℝ, F.rank = 1 →
      (∀ᶠ G in 𝓝 F, G.rank = 1 ↔ G.det = 0) ∧
      Module.finrank ℝ (tangentSpace F) = 3 ∧ Module.finrank ℝ (normalSpace F) = 1

end WantedExt.LinearAlgebra.Matrix.FixedRankSchurChartWanted
