/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Encoding
public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Membership
import CSLibExt.Complexity.NPComplete.FixedKColorabilityHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# NP-completeness of total coloring regular bipartite graphs

Use fixed vertex colorability with the same palette for hardness. The reduction uses
mirrored blocks to transmit a color between occurrences of a vertex in the edge list.
-/

/-
Source:
C. J. H. McDiarmid and A. Sánchez-Arroyo, "Total colouring regular bipartite graphs is
NP-hard", Discrete Mathematics 124 (1994), 155-162, doi:10.1016/0012-365X(92)00058-Y;
A. Sánchez-Arroyo, "Determining the total colouring number is NP-hard", Discrete Mathematics
78 (1989), 315-319, doi:10.1016/0012-365X(89)90187-8.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

/-- **TOTAL COLORING OF REGULAR BIPARTITE GRAPHS is NP-complete for every fixed `k ≥ 3`.**
Source: McDiarmid and Sánchez-Arroyo (1994); Sánchez-Arroyo (1989). -/
public theorem totalColoringRegularBipartite_npComplete (k : ℕ) (hk : 3 ≤ k) :
    totalColoringRegularBipartiteDec k ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L (totalColoringRegularBipartiteDec k) := by
  refine ⟨regularBipartite_mem_NP k (by omega), fun L hL => ?_⟩
  exact ((Cslib.Complexity.Karp.col3Dec_npHard L hL).trans
    (FixedKColorability.col3Dec_polyManyOneRed_fixedKColorability (k + 1) (by omega))).trans
      (fixedColor_reduction k hk)

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
