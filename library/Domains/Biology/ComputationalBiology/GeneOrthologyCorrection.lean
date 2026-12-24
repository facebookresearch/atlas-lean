/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA

/-!
# Gene tree correction guided by orthology

A gene tree on a finite set `L` of genes is a rooted binary tree on the vertices `L ⊕ I` whose
leaves are exactly the genes. It is reconciled with a rooted binary species tree by the LCA
reconciliation `IsLCAReconciliation` of the species of its genes, which makes each internal node a
speciation or a duplication. This module defines these events, the orthologous pairs of genes, the
false paralogous pairs of a set of pairs required to be orthologous, the node `h_{a,b}` and the
sets `H_{a,b}` and `H` of non-preservable nodes, the solutions of the Gene Orthology Correction
problem of Lafond, Semeria, Swenson, Tannier and El-Mabrouk, which satisfy the pairs at the least
Robinson–Foulds distance, and the requirement of their Clade Orthology Correction problem that
given clades be clades of speciation nodes.

## Main definitions

* `IsGeneTree`, `leafSpecies`, `clade`, `clades`: gene trees, the species of their leaves and their
  clades.
* `IsLCA`, `IsSpeciation`, `IsDuplication`: least common ancestors and the events of a reconciled
  tree.
* `AreOrthologs`, `SatisfiesOrthology`, `falseParalogs`: orthologous pairs and the false
  paralogous pairs of a set of pairs.
* `IsHighestBelow`, `nonPreservableOfPair`, `nonPreservable`: the node `h_{a,b}` and the sets
  `H_{a,b}` and `H`.
* `IsGOCSolution`, `SatisfiesClades`: solutions of the Gene Orthology Correction problem, and the
  gene trees satisfying the Clade Orthology Correction problem's requirement.

## References

* [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk,
  *Gene tree correction guided by orthology*][lafond2013orthology]
-/

public section

namespace Domains.Biology.ComputationalBiology.GeneOrthologyCorrection

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (rfDist)

variable {L I W : Type*} [Fintype L] [Fintype I]

/-- **Gene tree.** A rooted binary tree `T` on the vertices `L ⊕ I` is a gene tree on the genes `L`
when its leaves are exactly the genes `Sum.inl g`; its other vertices, the `Sum.inr i`, are its
internal nodes, the ancestral genes.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies")][lafond2013orthology]. -/
def IsGeneTree (T : RootedBinTree (L ⊕ I)) : Prop :=
  ∀ v, T.IsLeaf v ↔ ∃ g, v = Sum.inl g

omit [Fintype L] [Fintype I] in
/-- **Species labelling of the vertices of a gene tree**, in the form `IsLCAReconciliation` takes:
the gene `Sum.inl g` gets its species `sp g`, and every other vertex the root of the species tree
`TS`, a value that `IsLCAReconciliation` reads only at leaves.

Source: derived here. -/
def leafSpecies [Fintype W] (TS : RootedBinTree W) (sp : L → W) : L ⊕ I → W :=
  Sum.elim sp fun _ => TS.root

open Classical in
/-- **Clade of a vertex** `x` of a gene tree `T`: the genes `g` such that `x` is an ancestor of
`Sum.inl g` or is `Sum.inl g` itself.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies", the clade $l(x)$)][lafond2013orthology]. -/
noncomputable def clade (T : RootedBinTree (L ⊕ I)) (x : L ⊕ I) : Finset L :=
  Finset.univ.filter fun g => T.Le (Sum.inl g) x

open Classical in
/-- **Clades of a gene tree** `T`: the clades of its vertices. The Robinson–Foulds distance of two
gene trees `T` and `T'` on the same genes is
`Domains.Biology.Phylogenetics.RobinsonFouldsLCA.rfDist Finset.univ (clades T) (clades T')`, the
number of sets of at least two genes, other than the set of all genes, that are clades of exactly
one of the two trees.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies" and the section on the Robinson–Foulds
distance)][lafond2013orthology]. -/
noncomputable def clades (T : RootedBinTree (L ⊕ I)) : Finset (Finset L) :=
  Finset.univ.image (clade T)

/-- **Least common ancestor** of a set `X` of vertices of a rooted binary tree `T`: a vertex `z`
that is an ancestor-or-self of every vertex of `X` and a descendant-or-self of every common
ancestor-or-self of `X`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies", $\mathrm{lca}_T(X)$)][lafond2013orthology], which is
defined there for sets of leaves through proper ancestors; the two agree on sets of at least two
leaves. -/
def IsLCA {V : Type*} [Fintype V] (T : RootedBinTree V) (X : Finset V) (z : V) : Prop :=
  (∀ x ∈ X, T.Le x z) ∧ ∀ w, (∀ x ∈ X, T.Le x w) → T.Le z w

/-- **Speciation node** of a rooted binary tree `T` reconciled by `M`: an internal node `u` such
that `M u` differs from `M c` for every child `c` of `u`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies", the event $E(g)$)][lafond2013orthology]. -/
def IsSpeciation {V : Type*} [Fintype V] (T : RootedBinTree V) (M : V → W) (u : V) : Prop :=
  ¬ T.IsLeaf u ∧ ∀ c ∈ T.children u, M u ≠ M c

/-- **Duplication node** of a rooted binary tree `T` reconciled by `M`: an internal node `u` such
that `M u = M c` for some child `c` of `u`. Compare
`WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted.IsDup`, the duplication of a
general reconciliation, which also holds at a node whose two children have image paths sharing an
edge.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies", the event $E(g)$)][lafond2013orthology]. -/
def IsDuplication {V : Type*} [Fintype V] (T : RootedBinTree V) (M : V → W) (u : V) : Prop :=
  ¬ T.IsLeaf u ∧ ∃ c ∈ T.children u, M u = M c

open Classical in
/-- **Orthologous genes** of a gene tree `T` reconciled by `M`: genes `a` and `b` whose least common
ancestor is a speciation node.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Phylogenies")][lafond2013orthology]. -/
def AreOrthologs (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (a b : L) : Prop :=
  ∃ z, IsLCA T {Sum.inl a, Sum.inl b} z ∧ IsSpeciation T M z

/-- **A gene tree satisfies a set of pairs** `P` of genes, reconciled by `M`, when every pair of `P`
is a pair of orthologous genes.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Two correction problems")][lafond2013orthology]. -/
def SatisfiesOrthology (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (P : Finset (L × L)) :
    Prop :=
  ∀ p ∈ P, AreOrthologs T M p.1 p.2

open Classical in
/-- **False paralogous pairs** of a set `P` of pairs of genes, for a gene tree `T` reconciled by
`M`: the pairs `(a, b)` of `P` whose least common ancestor in `T` is a duplication node.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section on the Gene Orthology Correction problem, the set
$P_f$)][lafond2013orthology]. -/
noncomputable def falseParalogs (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W)
    (P : Finset (L × L)) : Finset (L × L) :=
  P.filter fun p => ∃ z, IsLCA T {Sum.inl p.1, Sum.inl p.2} z ∧ IsDuplication T M z

open Classical in
/-- **The node `h_{a,b}`.** For genes `a` and `b` of a gene tree `T` reconciled by `M` with the
species tree `TS`, where `sp` gives the species of the genes, let `r` be the least common ancestor
of `Sum.inl a` and `Sum.inl b` in `T` and `s` the least common ancestor of `sp a` and `sp b` in
`TS`. A vertex `h` is `h_{a,b}` when it lies on the path from `Sum.inl a` up to `r`, differs from
`r`, has `M h` a proper descendant of `s`, and every other vertex of that path above `h` and below
`r` has `M` not a proper descendant of `s`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section on the Gene Orthology Correction problem)][lafond2013orthology], with
"descendant" read as proper descendant, as the ATLAS roadmap page *Minimum Robinson–Foulds
correction for orthology constraints* reads it. -/
def IsHighestBelow [Fintype W] (TS : RootedBinTree W) (sp : L → W) (T : RootedBinTree (L ⊕ I))
    (M : L ⊕ I → W) (a b : L) (h : L ⊕ I) : Prop :=
  ∃ r s, IsLCA T {Sum.inl a, Sum.inl b} r ∧ IsLCA TS {sp a, sp b} s ∧
    T.Le (Sum.inl a) h ∧ T.Le h r ∧ h ≠ r ∧ TS.Le (M h) s ∧ M h ≠ s ∧
    ∀ y, T.Le h y → T.Le y r → y ≠ r → TS.Le (M y) s → M y ≠ s → y = h

open Classical in
/-- **Non-preservable nodes of a pair**, `H_{a,b}`: for genes `a` and `b` of a gene tree `T`
reconciled by `M` with the species tree `TS`, the proper ancestors of `h_{a,b}` (`IsHighestBelow`)
that are proper descendants of the least common ancestor of `Sum.inl a` and `Sum.inl b` in `T`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section on the Gene Orthology Correction problem)][lafond2013orthology]. -/
noncomputable def nonPreservableOfPair [Fintype W] (TS : RootedBinTree W) (sp : L → W)
    (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (a b : L) : Finset (L ⊕ I) :=
  Finset.univ.filter fun x => ∃ h r, IsHighestBelow TS sp T M a b h ∧
    IsLCA T {Sum.inl a, Sum.inl b} r ∧ T.Le h x ∧ x ≠ h ∧ T.Le x r ∧ x ≠ r

open Classical in
/-- **Non-preservable nodes**, `H`: for a gene tree `T` reconciled by `M` with the species tree `TS`
and a set `P` of pairs of genes, the union of the sets `H_{a,b}` (`nonPreservableOfPair`) over the
false paralogous pairs `(a, b)` of `P`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section on the Gene Orthology Correction problem)][lafond2013orthology]. -/
noncomputable def nonPreservable [Fintype W] (TS : RootedBinTree W) (sp : L → W)
    (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (P : Finset (L × L)) : Finset (L ⊕ I) :=
  (falseParalogs T M P).biUnion fun p => nonPreservableOfPair TS sp T M p.1 p.2

open Classical in
/-- **Solution of the Gene Orthology Correction problem.** For a gene tree `T` on the genes `L`, the
species `sp` of the genes in the species tree `TS`, and a set `P` of pairs of genes, a tree `T'` on
`L ⊕ J` with the map `M'` is a solution when `T'` is a gene tree on `L`, `M'` is its LCA
reconciliation with `TS`, `T'` satisfies `P` under `M'`, and the Robinson–Foulds distance of `T'`
from `T` is at most that of every gene tree on `L`, with internal vertices of any finite type
`K : Type`, that satisfies `P` under its LCA reconciliation with `TS`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Two correction problems", Problem 1)][lafond2013orthology]. -/
def IsGOCSolution [Fintype W] (TS : RootedBinTree W) (sp : L → W) (P : Finset (L × L))
    (T : RootedBinTree (L ⊕ I)) {J : Type*} [Fintype J] (T' : RootedBinTree (L ⊕ J))
    (M' : L ⊕ J → W) : Prop :=
  IsGeneTree T' ∧ IsLCAReconciliation T' TS (leafSpecies TS sp) M' ∧ SatisfiesOrthology T' M' P ∧
    ∀ (K : Type) [Fintype K] (T'' : RootedBinTree (L ⊕ K)) (M'' : L ⊕ K → W), IsGeneTree T'' →
      IsLCAReconciliation T'' TS (leafSpecies TS sp) M'' → SatisfiesOrthology T'' M'' P →
        rfDist Finset.univ (clades T) (clades T') ≤ rfDist Finset.univ (clades T) (clades T'')

/-- **A gene tree satisfies a family `C` of sets of genes**, under the map `M`, when each member of
`C` is the clade of a speciation node of it.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section "Two correction problems", the definition of a gene tree satisfying
a set of its clades, and Problem 2)][lafond2013orthology]; the ATLAS roadmap page *Minimum
Robinson–Foulds correction for orthology constraints* (item 3) states it as clades rooted at
speciations. -/
def SatisfiesClades (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (C : Finset (Finset L)) : Prop :=
  ∀ c ∈ C, ∃ z, clade T z = c ∧ IsSpeciation T M z

/-! ### Unfolding lemmas -/

-- Unfolds `IsGeneTree`.
theorem isGeneTree_iff (T : RootedBinTree (L ⊕ I)) :
    IsGeneTree T ↔ ∀ v, T.IsLeaf v ↔ ∃ g, v = Sum.inl g :=
  Iff.rfl

omit [Fintype L] [Fintype I] in
-- Evaluates `leafSpecies` at a gene.
theorem leafSpecies_inl [Fintype W] (TS : RootedBinTree W) (sp : L → W) (g : L) :
    leafSpecies (I := I) TS sp (Sum.inl g) = sp g := by
  rw [leafSpecies, Sum.elim_inl]

omit [Fintype L] [Fintype I] in
-- Evaluates `leafSpecies` at an internal vertex.
theorem leafSpecies_inr [Fintype W] (TS : RootedBinTree W) (sp : L → W) (i : I) :
    leafSpecies (L := L) TS sp (Sum.inr i) = TS.root := by
  rw [leafSpecies, Sum.elim_inr]

-- Unfolds membership in `clade`.
theorem mem_clade_iff (T : RootedBinTree (L ⊕ I)) (x : L ⊕ I) (g : L) :
    g ∈ clade T x ↔ T.Le (Sum.inl g) x := by
  simp [clade]

-- Unfolds membership in `clades`.
theorem mem_clades_iff (T : RootedBinTree (L ⊕ I)) (c : Finset L) :
    c ∈ clades T ↔ ∃ x, clade T x = c := by
  simp [clades]

-- Unfolds `IsLCA`.
theorem isLCA_iff {V : Type*} [Fintype V] (T : RootedBinTree V) (X : Finset V) (z : V) :
    IsLCA T X z ↔ (∀ x ∈ X, T.Le x z) ∧ ∀ w, (∀ x ∈ X, T.Le x w) → T.Le z w :=
  Iff.rfl

-- Unfolds `IsSpeciation`.
theorem isSpeciation_iff {V : Type*} [Fintype V] (T : RootedBinTree V) (M : V → W) (u : V) :
    IsSpeciation T M u ↔ ¬ T.IsLeaf u ∧ ∀ c ∈ T.children u, M u ≠ M c :=
  Iff.rfl

-- Unfolds `IsDuplication`.
theorem isDuplication_iff {V : Type*} [Fintype V] (T : RootedBinTree V) (M : V → W) (u : V) :
    IsDuplication T M u ↔ ¬ T.IsLeaf u ∧ ∃ c ∈ T.children u, M u = M c :=
  Iff.rfl

open Classical in
-- Unfolds `AreOrthologs`.
theorem areOrthologs_iff (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (a b : L) :
    AreOrthologs T M a b ↔ ∃ z, IsLCA T {Sum.inl a, Sum.inl b} z ∧ IsSpeciation T M z :=
  Iff.rfl

-- Unfolds `SatisfiesOrthology`.
theorem satisfiesOrthology_iff (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (P : Finset (L × L)) :
    SatisfiesOrthology T M P ↔ ∀ p ∈ P, AreOrthologs T M p.1 p.2 :=
  Iff.rfl

open Classical in
-- Unfolds membership in `falseParalogs`.
theorem mem_falseParalogs_iff (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (P : Finset (L × L))
    (p : L × L) : p ∈ falseParalogs T M P ↔
      p ∈ P ∧ ∃ z, IsLCA T {Sum.inl p.1, Sum.inl p.2} z ∧ IsDuplication T M z := by
  simp [falseParalogs]

open Classical in
-- Unfolds `IsHighestBelow`.
theorem isHighestBelow_iff [Fintype W] (TS : RootedBinTree W) (sp : L → W)
    (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (a b : L) (h : L ⊕ I) :
    IsHighestBelow TS sp T M a b h ↔ ∃ r s, IsLCA T {Sum.inl a, Sum.inl b} r ∧
      IsLCA TS {sp a, sp b} s ∧ T.Le (Sum.inl a) h ∧ T.Le h r ∧ h ≠ r ∧ TS.Le (M h) s ∧
        M h ≠ s ∧ ∀ y, T.Le h y → T.Le y r → y ≠ r → TS.Le (M y) s → M y ≠ s → y = h :=
  Iff.rfl

open Classical in
-- Unfolds membership in `nonPreservableOfPair`.
theorem mem_nonPreservableOfPair_iff [Fintype W] (TS : RootedBinTree W) (sp : L → W)
    (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (a b : L) (x : L ⊕ I) :
    x ∈ nonPreservableOfPair TS sp T M a b ↔ ∃ h r, IsHighestBelow TS sp T M a b h ∧
      IsLCA T {Sum.inl a, Sum.inl b} r ∧ T.Le h x ∧ x ≠ h ∧ T.Le x r ∧ x ≠ r := by
  simp [nonPreservableOfPair]

open Classical in
-- Unfolds `nonPreservable`.
theorem nonPreservable_eq [Fintype W] (TS : RootedBinTree W) (sp : L → W)
    (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (P : Finset (L × L)) :
    nonPreservable TS sp T M P =
      (falseParalogs T M P).biUnion fun p => nonPreservableOfPair TS sp T M p.1 p.2 := by
  rw [nonPreservable]

open Classical in
-- Unfolds `IsGOCSolution`.
theorem isGOCSolution_iff [Fintype W] (TS : RootedBinTree W) (sp : L → W) (P : Finset (L × L))
    (T : RootedBinTree (L ⊕ I)) {J : Type*} [Fintype J] (T' : RootedBinTree (L ⊕ J))
    (M' : L ⊕ J → W) : IsGOCSolution TS sp P T T' M' ↔
      IsGeneTree T' ∧ IsLCAReconciliation T' TS (leafSpecies TS sp) M' ∧
        SatisfiesOrthology T' M' P ∧
          ∀ (K : Type) [Fintype K] (T'' : RootedBinTree (L ⊕ K)) (M'' : L ⊕ K → W),
            IsGeneTree T'' → IsLCAReconciliation T'' TS (leafSpecies TS sp) M'' →
              SatisfiesOrthology T'' M'' P →
                rfDist Finset.univ (clades T) (clades T') ≤
                  rfDist Finset.univ (clades T) (clades T'') :=
  Iff.rfl

-- Unfolds `SatisfiesClades`.
theorem satisfiesClades_iff (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) (C : Finset (Finset L)) :
    SatisfiesClades T M C ↔ ∀ c ∈ C, ∃ z, clade T z = c ∧ IsSpeciation T M z :=
  Iff.rfl

end Domains.Biology.ComputationalBiology.GeneOrthologyCorrection
