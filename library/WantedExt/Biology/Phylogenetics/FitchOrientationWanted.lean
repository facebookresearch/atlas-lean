/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FitchOrientation

/-!
# Which transfers and Fitch arcs are forced by the leaf partition?
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FitchOrientation

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Cslib.Computability.Machines.MECWordRAM (Instruction)
open RobinsonFouldsLCA (lcaCluster)

/-- **Essential, forbidden and ambiguous separating edges and Fitch arcs.** Let $T$ be a
rooted phylogenetic gene tree (a hierarchy on a finite nonempty leaf set $L$, allowing
multifurcations). Let $P$ be a partition of $L$ compatible with $T$: deleting some set of
edges leaves precisely the blocks of $P$ as the nonempty leaf sets of components. Call any
such set separating. A block colours every vertex on the paths between its leaves, including
the leaves themselves. An edge is essential, forbidden or ambiguous if it occurs in all, none
or some but not all separating sets, respectively.

* An edge is essential exactly when both ends have colours and these differ, forbidden exactly
  when they share a colour, and ambiguous exactly when at least one end is uncoloured. There
  is a unique inclusion-maximal separating set, omitting exactly the forbidden edges.
* For distinct blocks $A,B$, the arc from $A$ to $B$ occurs for a separating set when the
  path from the LCA of $x,y$ down to $y$ meets the set for some $x$ in $A$ and $y$ in $B$,
  equivalently for every such choice. With the same all/none/mixed convention, it is essential
  exactly when there is a coloured inner vertex strictly above the LCA of $B$ and at or below
  the LCA of $A \cup B$. It is forbidden exactly when the LCA of $A$ lies strictly below that of
  $B$, and ambiguous exactly when the two LCAs are incomparable and no such vertex exists.
* Uniform word-RAM programs preprocess in at most $c |L|$ steps, answer any ordered distinct
  block query in at most $c$ steps preserving the preprocessed memory, and tabulate all such
  answers in at most $c |P|^2$ further steps from that memory, for a fixed positive $c$.
  The model here uses $c(1 + \lfloor\log_2 |L|\rfloor)$-bit words, arbitrary vertex and block
  numberings, parent pointers and block labels on leaves. Codes 1, 2 and 3 denote essential,
  forbidden and ambiguous. The machine and encoding conventions specify the time claim here,
  not a claim about the source's implementation.

Source: [D. Schaller, M. Hellmuth and P. F. Stadler, *Orientation of Fitch Graphs and
Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees* (arXiv:2112.00403,
Definitions 2–5, Proposition 3, Theorems 1–2 and
Corollaries 1, 5) (not read; unverified)][schaller2023orientation]. -/
theorem_wanted separating_edges_and_fitch_arcs :
    ∃ (c : ℕ) (pre query tabulate : List Instruction), 0 < c ∧
    ∀ {α : Type*} [DecidableEq α] {L : Finset α} (T : Finset (Finset α)) (P : Finpartition L),
      IsHierarchy L T → (∃ H, Separates T P H) →
      (∀ w v : ↥T, w ⋖ v →
        Classifies T P (fun H => w.val ∈ H)
          (∃ A B, HasColor T P v.val A ∧ HasColor T P w.val B ∧ A ≠ B)
          (∃ A, HasColor T P v.val A ∧ HasColor T P w.val A)
          (¬Colored T P v.val ∨ ¬Colored T P w.val)) ∧
      (∃ H, Maximal (Separates T P) H ∧ (∀ K, Maximal (Separates T P) K → K = H) ∧
        ∀ w ∈ T.erase L, w ∉ H ↔ ∀ K, Separates T P K → w ∉ K) ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
        let a := lcaCluster L T A
        let b := lcaCluster L T B
        let witness := ∃ v ∈ T, 1 < v.card ∧ Colored T P v ∧ b ⊂ v ∧ v ⊆ lcaCluster L T (A ∪ B)
        (∀ H, Separates T P H → ∀ x ∈ A, ∀ y ∈ B, FitchArc H x y ↔ QuotientArc A B H) ∧
        Classifies T P (QuotientArc A B) witness (a ⊂ b) (¬a ⊆ b ∧ ¬b ⊆ a ∧ ¬witness)) ∧
      AnswersWithin T P c pre query tabulate

end Domains.Biology.Phylogenetics.FitchOrientation
