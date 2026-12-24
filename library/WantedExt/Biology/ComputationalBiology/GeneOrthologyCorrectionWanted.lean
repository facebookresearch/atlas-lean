/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.GeneOrthologyCorrection

/-!
# Minimum Robinson–Foulds correction for orthology constraints

Let a gene tree be reconciled with a species tree by the LCA reconciliation, and let a symmetric
set of pairs of genes of different species be required to be orthologous. No gene tree making a
false paralogous pair orthologous keeps the clade of a node of `H_{a,b}`. Every solution of the
Gene Orthology Correction problem lies at Robinson–Foulds distance `2 |H|` from the gene tree, and
some solution keeps exactly the clades of the nodes outside `H`. Clades of duplication nodes can
all be made clades of speciation nodes of one gene tree exactly when none is mapped to a leaf of
the species tree and any two are disjoint or mapped to different species.

## References

* [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk,
  *Gene tree correction guided by orthology*][lafond2013orthology]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.GeneOrthologyCorrectionWanted

open Domains.Biology.ComputationalBiology.GeneOrthologyCorrection
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (rfDist)

open Classical in
/-- **Minimum Robinson–Foulds correction for orthology constraints.** Let `T` be a gene tree on the
finite set `L` of genes, `TS` a rooted binary species tree in which the species `sp g` of every
gene `g` is a leaf, `M` the LCA reconciliation of `T` with `TS`, and `P` a set of pairs of genes of
different species such that `(b, a) ∈ P` whenever `(a, b) ∈ P`. Write `H_{a,b}` for
`nonPreservableOfPair TS sp T M a b`, the non-preservable nodes of the pair `(a, b)`, and `H` for
`nonPreservable TS sp T M P`, their union over the false paralogous pairs of `P`.

1. If `(a, b)` is a false paralogous pair of `P` and a gene tree `T'` on `L`, under its LCA
   reconciliation `M'` with `TS`, makes `a` and `b` orthologous, then the clade of no node of
   `H_{a,b}` is a clade of `T'`. Every gene tree on `L` that satisfies `P` under its LCA
   reconciliation with `TS` lacks at least `|H|` of the clades of `T`.
2. Every solution `T'` of the Gene Orthology Correction problem lies at Robinson–Foulds distance
   `2 |H|` from `T` (the number of sets of at least two genes, other than the set of all genes,
   that are clades of exactly one of the two trees), and some solution has, among the clades of
   the nodes of `T`, exactly those of the nodes outside `H` as clades.
3. (Clade Orthology Correction.) For a set `X` of duplication nodes of `T`, some gene tree on `L`
   has, under its LCA reconciliation with `TS`, the clade in `T` of every node of `X` as the clade
   of one of its speciation nodes if and only if `M` maps no node of `X` to a leaf of `TS`, and
   any two distinct nodes of `X` have disjoint clades or different images under `M`.

Source: [M. Lafond, M. Semeria, K. M. Swenson, E. Tannier and N. El-Mabrouk, *Gene tree correction
guided by orthology* (section on the Gene Orthology Correction problem: Lemma 1 and Theorem 1,
with Lemmas 3 and 4; section on the Clade Orthology Correction problem: Theorem 2, for a gene
tree satisfying a set of its clades as defined in section "Two correction
problems")][lafond2013orthology]. -/
theorem_wanted rfOrthologyCorrection_spec {L I W : Type*} [Fintype L] [Fintype I] [Fintype W]
    (T : RootedBinTree (L ⊕ I)) (TS : RootedBinTree W) (sp : L → W) (M : L ⊕ I → W)
    (P : Finset (L × L)) (hT : IsGeneTree T) (hsp : ∀ g, TS.IsLeaf (sp g))
    (hM : IsLCAReconciliation T TS (leafSpecies TS sp) M) (hPsymm : ∀ p ∈ P, p.swap ∈ P)
    (hPsp : ∀ p ∈ P, sp p.1 ≠ sp p.2) :
    (∀ p ∈ falseParalogs T M P, ∀ (J : Type) [Fintype J] (T' : RootedBinTree (L ⊕ J))
        (M' : L ⊕ J → W), IsGeneTree T' → IsLCAReconciliation T' TS (leafSpecies TS sp) M' →
        AreOrthologs T' M' p.1 p.2 →
          ∀ x ∈ nonPreservableOfPair TS sp T M p.1 p.2, clade T x ∉ clades T') ∧
    (∀ (J : Type) [Fintype J] (T' : RootedBinTree (L ⊕ J)) (M' : L ⊕ J → W), IsGeneTree T' →
        IsLCAReconciliation T' TS (leafSpecies TS sp) M' → SatisfiesOrthology T' M' P →
          (nonPreservable TS sp T M P).card ≤ (clades T \ clades T').card) ∧
    (∀ (J : Type) [Fintype J] (T' : RootedBinTree (L ⊕ J)) (M' : L ⊕ J → W),
        IsGOCSolution TS sp P T T' M' →
          rfDist Finset.univ (clades T) (clades T') = 2 * (nonPreservable TS sp T M P).card) ∧
    (∃ (J : Type) (_ : Fintype J) (T' : RootedBinTree (L ⊕ J)) (M' : L ⊕ J → W),
        IsGOCSolution TS sp P T T' M' ∧
          ∀ x, clade T x ∈ clades T' ↔ x ∉ nonPreservable TS sp T M P) ∧
    ∀ X : Finset (L ⊕ I), (∀ x ∈ X, IsDuplication T M x) →
      ((∃ (J : Type) (_ : Fintype J) (T' : RootedBinTree (L ⊕ J)) (M' : L ⊕ J → W),
          IsGeneTree T' ∧ IsLCAReconciliation T' TS (leafSpecies TS sp) M' ∧
            SatisfiesClades T' M' (X.image (clade T))) ↔
        (∀ x ∈ X, ¬ TS.IsLeaf (M x)) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (clade T x) (clade T y) ∨ M x ≠ M y)

end WantedExt.Biology.ComputationalBiology.GeneOrthologyCorrectionWanted
