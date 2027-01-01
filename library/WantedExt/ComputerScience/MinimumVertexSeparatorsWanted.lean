/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.VertexSeparator

/-! # Minimum vertex separators on the word-RAM for simple graphs and arbitrary terminal sets -/

namespace Cslib.Algorithms.Lean.Graph.VertexSeparator

open Cslib.Computability.Machines.WordRAM
open EdmondsKarp

open Classical in
/-- **Minimum vertex separators by vertex splitting.** A single word-RAM program works for every
simple graph on `Fin n` and all vertex sets `Z`, `A`, `B`, even for `n = 0` or overlapping
sets. On the size, three membership vectors and dense adjacency matrix, it halts within
`C * (n + 1)^5` instructions. For `m` input words the width is `K * (log₂ m + 1)` bits with
integer logarithm and the full address space is available. `K` and `C` are fixed, and `n + 1`
fits in one word.

The run exhibits one dense Edmonds–Karp trace: the successive residual matrices from zero flow
to the computed flow occur in memory in order. Vertices outside `Z`, including terminals, have
unit in-to-out capacity; edges outside `Z` in both directions and the source and sink links
have capacity `n + 1` in place of infinity. The first `n` output cells indicate the crossing
unit arcs of the minimum residual cut, a smallest set `X` outside `Z` such that `Z ∪ X`
separates `A` from `B`. Its size equals the cut capacity and the maximum number of pairwise
vertex-disjoint paths from `A` to `B` outside `Z`, allowing singleton paths. The next `n` cells
indicate out-copy membership in the cut: off `Z ∪ X` these bits are one on `A`, zero on `B`,
and equal across every edge.

Source: ATLAS, *Minimum vertex separators by vertex splitting*, statement and proof sketch.
The memory layout and trace convention specify the implementation target here; `residualCut_spec`
proves the graph-theoretic conclusions, not the instruction bound.

Source: K. Menger, *Zur allgemeinen Kurventheorie*, Fundamenta Mathematicae 10,
1927 (not read; unverified).

Source: [L. R. Ford Jr. and D. R. Fulkerson,
*Flows in Networks*][ford1962flows] (not read; unverified).

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
Springer, 2003 (not read; unverified). -/
public theorem_wanted minimum_vertex_separators :
    ∃ (P : List Instruction) (K C : ℕ),
      let w := fun m : ℕ => K * (m.log2 + 1)
      let cells := fun m => 2 ^ w m
      FineGrainedWidth w ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Z A B : Finset (Fin n)),
        let m := n + (n + (n + n * n)) + 1
        let data := input G Z A B (w m)
        let c := capacity G Z A B
        let f := edmondsKarp c (source n) (sink n)
        let S := residualCut c f (source n)
        n + 1 < 2 ^ w m ∧ IsOptimal G Z A B S ∧
        ∃ t σ, t ≤ C * (n + 1) ^ 5 ∧ RunsIn P w cells data t σ ∧
          DenseTrace P data (cells m) t c (source n) (sink n) f ∧
          ∀ v : Fin n, Stores σ v.val (if v ∈ extract Z S then 1 else 0) ∧
            Stores σ (n + v.val) (if v ∈ side S then 1 else 0)

end Cslib.Algorithms.Lean.Graph.VertexSeparator
