/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.Phylogenetics.QuasiBestMatchGraph

/-!
# Characterization and recognition of quasi-best match graphs

The structural statements use hierarchies of clusters. The recognition bound uses one
uniform word-RAM program on numbered vertices, colours and an array of directed edges.
-/

@[expose] public section

namespace Biology.Phylogenetics.QuasiBestMatch

open WantedExt.Biology.AhoTreeCharacterizationWanted
open Cslib.Computability.Machines.MECWordRAM

/-- Input format for recognition. `rowCount` and `siteCount` give the vertex and arc
counts. At index `i`, `depth` gives the vertex colour and `row` and `allele` give the
source and target of the indexed arc. Invalid array indices read as zero. The fields
of this format use only the first address register. -/
def recognitionInput {n k : ℕ} (σ : Fin n → Fin k) (edges : Array (Fin n × Fin n)) :
    InputField → ℕ → ℕ → ℕ := fun field i _ =>
  match field with
  | .rowCount => n
  | .siteCount => edges.size
  | .depth => if h : i < n then (σ ⟨i, h⟩).val else 0
  | .row => (edges[i]?.map fun e => e.1.val).getD 0
  | .allele => (edges[i]?.map fun e => e.2.val).getD 0

/-- Quasi-best match graphs admit a uniform recognition algorithm in `O(m n² log n)`
word-RAM steps for `n` vertices and `m` arcs. Colours are numbered without gaps and
arcs are supplied once each in arbitrary order. Register zero is nonzero for acceptance.
Words have a constant multiple of `1 + ⌊log₂ n⌋` bits. The additive constant in the step
budget allows the machine to check the arc count and halt even on edgeless inputs. -/
def HasRecognitionAlgorithm : Prop :=
  ∃ (program : List Instruction) (w C : ℕ), 3 ≤ w ∧
    ∀ (n k : ℕ) (G : Digraph (Fin n)) (σ : Fin n → Fin k) (edges : Array (Fin n × Fin n)),
      0 < n → Function.Surjective σ → (∀ x y, G.Adj x y → σ x ≠ σ y) →
      edges.toList.Nodup → (∀ x y, (x, y) ∈ edges ↔ G.Adj x y) →
      let state := run (2 ^ (w * (1 + Nat.log2 n))) program (recognitionInput σ edges)
        (C * (1 + edges.size * n ^ 2 * Nat.log2 n))
      state.halted = true ∧ (state.registers 0 ≠ 0 ↔ IsQuasiBestMatchGraph G σ)

/-- Among finite coloured digraphs, the quasi-best match graphs are exactly the graphs
obtained from a best match graph by deleting whole out-neighbourhoods independently for
each vertex and target colour. They are closed under restriction to nonempty induced
subgraphs with the inherited colouring (a hierarchy has a nonempty root cluster).

For a proper colouring, being a quasi-best match graph is equivalent to the existence
of a tree displaying all informative triples and avoiding every forbidden triple. Each
such tree admits a truncation explaining the graph. When the palette consists of the
colours used, the best match graphs are precisely the quasi-best match graphs with an
outgoing arc from each leaf to every other colour. For properly coloured graphs on `n > 0`
vertices with `m` arcs, recognition has a uniform `O(m n² log n)` word-RAM bound, with
constant time for `m = 0`.

Source: [A. Korchmaros, D. Schaller, M. Hellmuth and P. F. Stadler, *Quasi-best match graphs*
(arXiv:2109.10235, Theorem 3.4, Corollary 3.6, Theorems 4.2–4.3 and Corollary 4.4)
(not read; unverified)][korchmaros2023quasi]. -/
public theorem_wanted quasiBestMatchGraph_characterization :
    (∀ (α S : Type*) [Fintype α] [DecidableEq α] (G : Digraph α) (σ : α → S),
      (IsQuasiBestMatchGraph G σ ↔
        ∃ B : Digraph α, IsBestMatchGraph B σ ∧ ∀ x s,
          colourOutNeighbours G σ x s = colourOutNeighbours B σ x s ∨
          colourOutNeighbours G σ x s = ∅) ∧
      (IsQuasiBestMatchGraph G σ → ∀ U : Finset α, U.Nonempty →
        IsQuasiBestMatchGraph (α := ↥U) ⟨fun x y => G.Adj x.val y.val⟩ (fun x => σ x.val)) ∧
      ((∀ x y, G.Adj x y → σ x ≠ σ y) →
        (IsQuasiBestMatchGraph G σ ↔ ∃ H, RespectsTriples H G σ) ∧
        (∀ H, RespectsTriples H G σ → QuasiExplains H G σ)) ∧
      (Function.Surjective σ →
        (IsBestMatchGraph G σ ↔ IsQuasiBestMatchGraph G σ ∧
          ∀ x s, s ≠ σ x → (colourOutNeighbours G σ x s).Nonempty))) ∧
    HasRecognitionAlgorithm

end Biology.Phylogenetics.QuasiBestMatch
