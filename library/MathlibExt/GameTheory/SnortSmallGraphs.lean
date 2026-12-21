/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RookGraph
public import MathlibExt.GameTheory.SnortQueenGraph

/-!
# Snort on small graphs

Outcomes of Snort on two-vertex graphs and on the $2 \times 2$ queen's and rook's graphs, each
found by evaluating the game.
-/

namespace MetaMathlibExt

/-- **Snort on two vertices.** The first player wins Snort on the complete graph $K_2$, and
the second player wins Snort on the graph with two vertices and no edges.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 1; characteristic
check of `snortMoverWins`. -/
public theorem snort_two_vertices :
    SnortFirstPlayerWins (⊤ : SimpleGraph (Fin 2)) ∧
      SnortSecondPlayerWins (⊥ : SimpleGraph (Fin 2)) := by
  unfold SnortFirstPlayerWins SnortSecondPlayerWins; decide

/-- **Snort on the $2 \times 2$ queen's and rook's graphs.** The first player wins Snort on
the queen's graph of the $2 \times 2$ board (the Peaceable Queens game), and the second
player wins Snort on the rook's graph of the $2 \times 2$ board (the Peaceable Rooks game).

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 5; characteristic
check of `queenGraph` and `SimpleGraph.rookGraph`. -/
public theorem snort_two_by_two :
    SnortFirstPlayerWins (queenGraph 2 2) ∧ SnortSecondPlayerWins (SimpleGraph.rookGraph 2 2) := by
  unfold SnortFirstPlayerWins SnortSecondPlayerWins; decide

end MetaMathlibExt
