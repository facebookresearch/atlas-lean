/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Factorization.NMF
public import MathlibExt.Geometry.Polytope.Faces

namespace MathlibExt.Geometry.Polytope

/-- **Slack matrix of a nested pair of polytopes.** For a finite generating presentation
`P = conv {v j}` and an inequality presentation `Q = {x | A x ≤ b}` of a polytope containing
`P`, there is a unique entrywise nonnegative matrix with entries `S i j = b i - Aᵢ vⱼ`.
Its nonnegative rank is the least inner dimension of an exact factorization into two
entrywise nonnegative matrices. Real entries with explicit nonnegativity express the
nonnegative-real matrix using the existing `Cslib.MachineLearning.NMF.nonnegRank` API.

The polytope assumption on `Q` is a finite convex-hull presentation, as in
`MathlibExt.Geometry.Polytope.faces`. Setting `Q = P` gives the ordinary slack matrix of
`P` relative to its generating and inequality presentations.

Sources: M. Yannakakis, *Expressing Combinatorial Optimization Problems by Linear Programs*,
Journal of Computer and System Sciences 43 (1991), 441–466; G. Braun, S. Fiorini,
S. Pokutta and D. Steurer, *Approximation Limits of Linear Programs (Beyond Hierarchies)*,
FOCS (2012), arXiv:1204.0957. -/
public theorem_wanted exists_slackMatrix {d f N : ℕ}
    (v : Fin N → Fin d → ℝ) (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ)
    (P Q : Set (Fin d → ℝ))
    (hP : P = convexHull ℝ (Set.range v))
    (hQ : ∃ s : Finset (Fin d → ℝ), Q = convexHull ℝ (s : Set (Fin d → ℝ)))
    (hineq : Q = {x | A.mulVec x ≤ b}) (hPQ : P ⊆ Q) :
    ∃! S : Matrix (Fin f) (Fin N) ℝ,
      (∀ i j, S i j = b i - (A.mulVec (v j)) i) ∧
      (∀ i j, 0 ≤ S i j) ∧
      IsLeast {r : ℕ | ∃ (U : Matrix (Fin f) (Fin r) ℝ)
          (V : Matrix (Fin r) (Fin N) ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ S = U * V}
        (Cslib.MachineLearning.NMF.nonnegRank S)

end MathlibExt.Geometry.Polytope
