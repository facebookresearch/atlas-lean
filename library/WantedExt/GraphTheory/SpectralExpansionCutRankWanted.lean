/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Combinatorics.RotationMapExpansion

/-!
# Spectral expanders have large cut rank across balanced cuts

For a simple `d`-regular graph with absolute spectral expansion `μ`, Tanner's lower bound on the
neighbourhood of a vertex set, together with the observation that the exterior neighbours of `S`
are covered by the neighbourhoods of the vertices indexing a row basis of the `S × (V ∖ S)`
adjacency submatrix, bounds the rank of that submatrix (the cut rank of `S`) from below, over every
field.

Sources: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), 439–561, Theorem 4.15 (Tanner); C. Lee, J. Lee and S. Oum,
*Rank-width of random graphs*, J. Graph Theory 70 (2012), 339–347 (arXiv:1001.0461), for cut rank
and the idea of bounding cut rank on expanding cuts. The sources do not prove the cut-rank bounds
themselves.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.SpectralExpansionCutRank

open MathlibExt.Combinatorics

/-- **Spectral expanders have large cut rank across balanced cuts.** Let `G` be a simple graph on
a finite vertex set `V` with `n` elements, and let `R` be a rotation map whose adjacency matrix is
that of `G`, so that `G` is `d`-regular with `d = |L| ≥ 1` (no loops or parallel edges). Let
`μ = R.walkLambda` be its absolute spectral expansion, and, for a field `𝕂` and `S ⊆ V`, let
`cutrank(S)` be the rank over `𝕂` of the `S × (V ∖ S)` submatrix of the adjacency matrix of `G`.

1. *(Tanner's estimate.)* Every set `S` with `s` elements has at least `s n / (s + μ² (n - s))`
   neighbours: `s n ≤ |N(S)| (s + μ² (n - s))`, where `N(S)` is the set of vertices adjacent to a
   vertex of `S`.
2. For every `S` with `|S| = s`, `(1 - μ²) s (n - s) ≤ d · cutrank(S) · (s + μ² (n - s))`.
3. If `d = 7` and `μ ≤ 7/10`, every `S` with `n/3 ≤ |S| ≤ 2n/3` has `cutrank(S) ≥ n/41`.

The degree is taken positive: for `d = 0` the normalized walk is the zero map, `walkLambda` is `0`,
and items 1 and 2 fail for `0 < s < n`.

The sources do not prove items 2 and 3. Item 2 follows from item 1, since the exterior neighbours
of `S` are covered by the neighbourhoods of the vertices indexing a row basis of the cut matrix,
each with `d` vertices. Item 3 follows by evaluating item 2 at `d = 7` and `μ = 7/10` for
`n/3 ≤ |S| ≤ n/2`, using `cutrank(S) = cutrank(V ∖ S)` for the other half.

Sources: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), 439–561, Section 4.6.1, Theorem 4.15 (Tanner, with `α` the normalized
second eigenvalue in absolute value), which is item 1; C. Lee, J. Lee and S. Oum, *Rank-width of
random graphs*, J. Graph Theory 70 (2012), 339–347 (arXiv:1001.0461), Section 2 (cut rank, there
over `𝔽₂`), and Lemma 4.3 with Theorem 4.4 for the idea of bounding cut rank on expanding cuts. -/
theorem_wanted spectralExpansion_cutRank {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [Nonempty L] (G : SimpleGraph V) [DecidableRel G.Adj] (R : RotationMap V L)
    (hR : R.adjMatrix = G.adjMatrix ℝ) (𝕂 : Type*) [Field 𝕂] :
    let n : ℝ := Fintype.card V
    let μ : ℝ := R.walkLambda
    let cutrank : Finset V → ℝ := fun S =>
      ((G.adjMatrix 𝕂).submatrix (fun i : S => (i : V))
        (fun j : {v : V // v ∉ S} => (j : V))).rank
    (∀ S : Finset V, (S.card : ℝ) * n ≤
      ((Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v).card : ℝ) *
        (S.card + μ ^ 2 * (n - S.card))) ∧
    (∀ S : Finset V, (1 - μ ^ 2) * S.card * (n - S.card) ≤
      Fintype.card L * cutrank S * (S.card + μ ^ 2 * (n - S.card))) ∧
    (Fintype.card L = 7 → μ ≤ 7 / 10 → ∀ S : Finset V, n / 3 ≤ S.card → (S.card : ℝ) ≤ 2 * n / 3 →
      n / 41 ≤ cutrank S)

end MathlibExt.GraphTheory.SpectralExpansionCutRank
