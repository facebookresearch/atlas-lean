/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.GeneDuplicationTriples
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Species-consistent orthology relations -/

namespace WantedExt.Biology.Phylogenetics.SpeciesConsistentOrthology

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy Triplet DisplaysTriplet)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (lcaCluster)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children)
open WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted (SpeciesTree)
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted (IsLCAReconciliation)
open Finset (univ)
open SimpleGraph (pathGraph)
open scoped SimpleGraph

open Classical in
/-- Let $s$ assign each gene of a finite nonempty family to one of finitely many species.
A DS-tree is a rooted gene tree with its internal nodes marked as speciations or duplications.
A pair of distinct genes is orthologous if its least common ancestor is a speciation, and
paralogous otherwise. A tree satisfies a graph if its orthologous pairs are exactly the edges.
For a rooted species tree $S$, consistency requires that at each speciation the species LCAs
of the distinct child subtrees have pairwise disjoint clusters.

The ATLAS page attributes the following claims to Lafond, Dondi and El-Mabrouk. A simple graph
with no edge within a species is satisfiable exactly when it has no induced four-vertex path.
If satisfiable, it has an $S$-consistent realisation exactly when $S$ displays $s(x)s(y)|s(z)$
for every induced path $x-z-y$ with $s(x) ≠ s(y)$. For binary $S$, every consistent DS-tree
has a binary consistent counterpart with the same orthologous and paralogous pairs.

General trees are represented by their clusters, with unary nodes suppressed. In the binary
clause `SpeciesTree` supplies a rooted binary tree with a bijection from its labels to its
leaves, applied both to species and to genes. The map `lab` extends the species assignment
on gene leaves; the values of `lab` at internal nodes do not enter the LCA reconciliation.
At an internal node `v`, `label v` means speciation. Incomparability of the child images is
checked at speciations on ordered pairs of distinct children, and each split's label fixes
the relation between any two genes on opposite sides of the split.

Source: [M. Lafond, R. Dondi and N. El-Mabrouk, *The link between orthology relations and gene
trees: a correction perspective*
(Definitions 1–2, Theorems 1–2 and Lemma 1) (not read; unverified)][lafond2016orthology]. -/
public theorem_wanted relationGraph_characterization {Γ X : Type*} [Fintype Γ] [Nonempty Γ]
    [Fintype X] (s : Γ → X) :
    let consistent (S : Finset (Finset X)) (G : Finset (Finset Γ)) (spec : Finset Γ → Prop) :=
      ∀ C ∈ G, spec C → ∀ A ∈ children G C, ∀ B ∈ children G C, A ≠ B →
        Disjoint (lcaCluster univ S (A.image s)) (lcaCluster univ S (B.image s))
    (∀ R : SimpleGraph Γ, (∀ x y, R.Adj x y → s x ≠ s y) →
      let realizes (G : Finset (Finset Γ)) (spec : Finset Γ → Prop) :=
        IsHierarchy univ G ∧ ∀ x y, x ≠ y → (R.Adj x y ↔ spec (lcaCluster univ G {x, y}))
      let satisfiable := ∃ G spec, realizes G spec
      (satisfiable ↔ ¬ pathGraph 4 ⊴ R) ∧
      (satisfiable → ∀ S, IsHierarchy (univ : Finset X) S →
        ((∃ G spec, realizes G spec ∧ consistent S G spec) ↔
          ∀ x y z, R.Adj z x → R.Adj z y → ¬ R.Adj x y → s x ≠ s y →
            DisplaysTriplet S (⟨s x, s y, s z⟩ : Triplet X)))) ∧
    (∀ T : SpeciesTree X,
      let S := univ.image fun v => univ.filter fun x => T.tree.Le (T.leaf x).val v
      ∀ G spec, IsHierarchy univ G → consistent S G spec →
        ∃ (U : SpeciesTree Γ) (label : U.V → Prop) (lab M : U.V → T.V),
          (∀ x, lab (U.leaf x).val = (T.leaf (s x)).val) ∧
          IsLCAReconciliation U.tree T.tree lab M ∧
          ∀ v, ∀ a ∈ U.tree.children v, ∀ b ∈ U.tree.children v, a ≠ b →
            (label v → ¬ T.tree.Le (M a) (M b)) ∧
            ∀ x y, U.tree.Le (U.leaf x).val a → U.tree.Le (U.leaf y).val b →
              (label v ↔ spec (lcaCluster univ G {x, y})))

end WantedExt.Biology.Phylogenetics.SpeciesConsistentOrthology
