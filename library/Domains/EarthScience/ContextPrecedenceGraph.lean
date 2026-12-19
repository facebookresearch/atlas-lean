/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-! # Context precedence graphs from archaeological observation records -/

namespace WantedExt.EarthScience

/-- Construct the context precedence record for a finite register `V` of distinct deposit
and interface identifiers and accepted observation rows indexed by `R`. Each `rows r` stores
its younger identifier, older identifier and supporting evidence, in that order; `hDistinct`
requires distinct endpoints. The returned record retains the entire indexed row family and
its evidence, a graph on all of `V`, and a strict-precedence consistency proposition.

An edge `u → v` exists exactly when a retained row names `u` as older and `v` as younger:
earlier formation points to later formation. Registered identifiers without observations
remain vertices. Different row indices may record the same pair; all such rows are retained,
while adjacency is a proposition and therefore carries no parallel-edge multiplicity.
Consistency is equivalent to `Digraph.IsAcyclic`; it is not assumed of the input rows.

The observations are accepted interpretations of contacts. Acyclicity tests their mutual
contradiction, not their archaeological accuracy, and does not date finds. Empty registers
are allowed, and no finiteness assumption is imposed on the row index type.

Sources: T. S. Dye and C. E. Buck, “Archaeological sequence diagrams and Bayesian
chronological models,” *Computing the Sequence Diagram*: “Identification of Contexts,”
“Observed Stratigraphic Relationships” (Fig. 3), and “Parts of Once-Whole Contexts,”
https://eprints.whiterose.ac.uk/id/eprint/90295/1/accepted_paper.pdf.
The older-to-younger direction here reverses the paper's younger-first arc convention.
E. C. Harris, *Principles of Archaeological Stratigraphy*, 2nd edition, Chapter 5,
“The laws of archaeological stratigraphy,” and Chapter 7 on interfaces,
https://www.sciencedirect.com/book/monograph/9780123266514/principles-of-archaeological-stratigraphy.
-/
@[expose, nolint unusedArguments defsWithUnderscore]
public def context_precedence_graph
    (V : Type*) [Finite V] (R Evidence : Type*)
    (rows : R → V × V × Evidence)
    (hDistinct : ∀ r : R, (rows r).1 ≠ (rows r).2.1) :
    { record : (R → V × V × Evidence) × Digraph V × Prop //
      let retained := record.1
      let G := record.2.1
      let consistent := record.2.2
      retained = rows ∧
        (∀ u v : V, G.Adj u v ↔
          ∃ r : R, (retained r).2.1 = u ∧ (retained r).1 = v) ∧
        (consistent ↔ G.IsAcyclic) } :=
  let G : Digraph V := { Adj := fun u v => ∃ r : R, (rows r).2.1 = u ∧ (rows r).1 = v }
  ⟨(rows, G, G.IsAcyclic), rfl, fun _ _ => Iff.rfl, Iff.rfl⟩

end WantedExt.EarthScience
