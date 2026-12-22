/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe
public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal

/-!
# Standard loss count of an incomplete gene tree under taxon sampling

Let `ST` be a rooted binary species tree and `gt` a rooted binary gene tree whose leaves are
labelled by species, possibly with repeats, with leaf-species set `L(gt) ⊆ L(ST)`
(`leafSpecies`); `gt` is **incomplete** if `L(gt) ≠ L(ST)` (`IsCompleteGeneTree`). The **LCA
mapping** (`IsLCAReconciliation`) sends each gene leaf to its species leaf and each internal
gene vertex to the least common ancestor of the images of its children; an internal node is a
**duplication** if it shares its image with a child, and a **speciation** otherwise.

`ST(gt)` is the restriction of `ST` to `L(gt)` with degree-2 nodes suppressed
(`IsTaxonRestriction`). The source's per-node loss term `F(u, S)` agrees with the loss term
`lossAt` of `Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe`: for the LCA
map, `IsDup` holds exactly when the image is shared with a child, and with `d(s, s')` one less
than the edge distance when `s ≠ s'`, each of the four cases of `F` gives the same value as
`∑_c dist + 2 * (δ - 1)`. The **standard loss count** `L_std(gt, ST) = ∑_u F(u, ST(gt))` is hence
`stdLossCount`, the gene-loss cost of the restriction-level LCA map.

A **completion** of `gt` (`IsCompletion`) is a complete binary gene tree obtained by inserting
every missing species (at least once, possibly several times). `L_samp(gt, ST)`
(`IsSampLossCount`) is the minimum of `L_std(t, ST)` over completions `t` of `gt`: since a
completion is complete, `L_std(t, ST)` there is the gene-loss cost of its LCA map over the full
species tree. The minimum is attained by an LCA map and lies below the loss cost of every
reconciliation of every completion, since the LCA map minimizes losses (`lca_optimal`).

**Theorem 1** (`stdLossCount_eq_sampLossCount`). For every such `gt` and `ST`, the LCA mapping
is a reconciliation minimizing the number of duplications, the number of losses and their sum
when incompleteness is due to sampling, and `L_std(gt, ST) = L_samp(gt, ST)`. Moreover some
completion `t*` attains simultaneously the minimum number of duplications and of losses. The
first three conjuncts are the duplication, loss and duplication-plus-loss conclusions of
`lca_optimal` (at the full species tree for duplications, at the restriction `ST(gt)` for
losses and the sum); the remaining conjuncts are the sampling claims: the LCA duplication
count is below every completion's, `L_std(gt, ST)` is the sampling loss count, the LCA
duplication-plus-loss score is below every completion's, and the simultaneous minimizer `t*`
has exactly the LCA duplication count and the standard loss count.

Rooted binary trees, reconciliations and their duplication, loss and deep-coalescence costs
come from `Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe`, and optimality
of the LCA reconciliation over reconciliations is `lca_optimal` of
`Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal`. Finiteness comes from the
`Fintype` parameters of `RootedBinTree`, and gene leaves map to species leaves (`hlab`), as in
`lca_optimal`.

Sources: M. S. Bayzid and T. Warnow, "Gene tree parsimony for incomplete gene trees:
addressing true biological loss", Algorithms for Molecular Biology 13:1 (2018), Theorem 1 and
Eq. (1), doi:10.1186/s13015-017-0120-1, PMCID PMC5774205.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.IncompleteGeneTreeSamplingWanted

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

open Classical in
/-- The leaf-species set `L(gt)`: the species labelling the leaves of the gene tree. -/
noncomputable def leafSpecies {G S : Type*} [Fintype G] [Fintype S]
    (TG : RootedBinTree G) (lab : G → S) : Finset S :=
  (Finset.univ.filter fun x => TG.IsLeaf x).image lab

open Classical in
/-- `gt` is **complete** for `ST`: every species leaf labels a gene leaf, so `L(gt) = L(ST)`;
it is **incomplete** otherwise. -/
def IsCompleteGeneTree {G S : Type*} [Fintype G] [Fintype S]
    (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S) : Prop :=
  leafSpecies TG lab = Finset.univ.filter fun s => TS.IsLeaf s

/-- `TS'` with `emb` is the **restriction** of the species tree `TS` to the `present` species
(`ST(gt)` of the source, with degree-2 nodes suppressed): `emb` injects the vertices, the
leaves of `TS'` are exactly the `present` species leaves, and ancestor-or-self relations are
preserved and reflected. -/
def IsTaxonRestriction {S S' : Type*} [Fintype S] [Fintype S']
    (TS : RootedBinTree S) (present : Finset S) (TS' : RootedBinTree S') (emb : S' → S) :
    Prop :=
  Function.Injective emb ∧
    (∀ x', TS'.IsLeaf x' ↔ TS.IsLeaf (emb x') ∧ emb x' ∈ present) ∧
    (∀ x' y', TS'.Le x' y' ↔ TS.Le (emb x') (emb y')) ∧
    ∀ s, s ∈ present → ∃ x', emb x' = s

/-- A **completion** of the gene tree `gt` is a complete binary gene tree obtained by inserting
every missing species (at least once, possibly several times): `gt` embeds in `t` preserving
and reflecting ancestor-or-self relations and leaf labels, and every new leaf is labelled by a
species missing from `gt`. -/
def IsCompletion {G G' S : Type*} [Fintype G] [Fintype G'] [Fintype S]
    (TS : RootedBinTree S) (TG : RootedBinTree G) (lab : G → S)
    (TG' : RootedBinTree G') (lab' : G' → S) : Prop :=
  IsCompleteGeneTree TG' TS lab' ∧
    ∃ φ : G → G', Function.Injective φ ∧
      (∀ v u, TG.Le v u ↔ TG'.Le (φ v) (φ u)) ∧
      (∀ x, TG.IsLeaf x → TG'.IsLeaf (φ x) ∧ lab' (φ x) = lab x) ∧
      ∀ y, TG'.IsLeaf y → (∃ x, TG.IsLeaf x ∧ φ x = y) ∨ lab' y ∉ leafSpecies TG lab

/-- The **standard loss count** `L_std(gt, ST)`: the gene-loss cost of the LCA map over the
restriction `ST(gt)` of the species tree to the species present in the gene tree. -/
noncomputable def stdLossCount {G S' : Type*} [Fintype G] [Fintype S']
    (TG : RootedBinTree G) (TS' : RootedBinTree S') (MR : G → S') : ℤ :=
  gl TG TS' MR

/-- `v` is the **sampling loss count** `L_samp(gt, ST)`: the minimum of `L_std(t, ST)` over
completions `t` of `gt`, attained by the LCA map of some completion and below the loss cost of
every reconciliation of every completion. Since a completion is complete, `L_std(t, ST)` is the
gene-loss cost of its LCA map over the full species tree. -/
def IsSampLossCount {G S : Type*} [Fintype G] [Fintype S]
    (TS : RootedBinTree S) (TG : RootedBinTree G) (lab : G → S) (v : ℤ) : Prop :=
  (∃ (G' : Type*) (_ : Fintype G') (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
    IsCompletion TS TG lab TG' lab' ∧
      IsLCAReconciliation TG' TS lab' M' ∧ gl TG' TS M' = v) ∧
    ∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
      IsCompletion TS TG lab TG' lab' →
        IsReconciliation TG' TS lab' M' → v ≤ gl TG' TS M'

/-- **LCA optimality and the sampling loss count for incomplete gene trees.** (Bayzid and Warnow
2018, Theorem 1). For a rooted binary gene tree `gt` with leaf labels in the rooted binary species
tree `ST`, LCA map `M`, and restriction `ST(gt)` with restriction-level LCA map `MR`: the LCA map
minimizes duplications among reconciliations into `ST`, and losses and the duplication-plus-loss sum
among reconciliations into `ST(gt)` (the `lca_optimal` conclusions); its duplication count is below
every completion's, for LCA maps and for arbitrary reconciliations; the standard loss count is the
sampling loss count (`L_std(gt, ST) = L_samp(gt, ST)`); the LCA duplication-plus-loss score is below
every completion's score; and some completion `t*` with LCA map attains simultaneously the minimum
number of duplications and of losses, with exactly the LCA duplication count and the standard loss
count.

Source: M. S. Bayzid and T. Warnow, Algorithms for Molecular Biology 13:1 (2018),
Theorem 1 and Eq. (1), doi:10.1186/s13015-017-0120-1. -/
public theorem_wanted stdLossCount_eq_sampLossCount
    {G S : Type*} [Fintype G] [Fintype S]
    (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (hlab : ∀ x, TG.IsLeaf x → TS.IsLeaf (lab x))
    (M : G → S) (hM : IsLCAReconciliation TG TS lab M)
    {S' : Type*} [Fintype S'] (TS' : RootedBinTree S') (emb : S' → S)
    (labR : G → S') (MR : G → S')
    (hRst : IsTaxonRestriction TS (leafSpecies TG lab) TS' emb)
    (hemb_lab : ∀ x, TG.IsLeaf x → emb (labR x) = lab x)
    (hemb_M : ∀ u, emb (MR u) = M u)
    (hMR : IsLCAReconciliation TG TS' labR MR) :
    (∀ (f : G → S), IsReconciliation TG TS lab f → gd TG TS M ≤ gd TG TS f) ∧
      (∀ (f : G → S'), IsReconciliation TG TS' labR f → gl TG TS' MR ≤ gl TG TS' f) ∧
      (∀ (f : G → S'), IsReconciliation TG TS' labR f →
        gd TG TS' MR + gl TG TS' MR ≤ gd TG TS' f + gl TG TS' f) ∧
      (∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
        IsCompletion TS TG lab TG' lab' →
          IsLCAReconciliation TG' TS lab' M' → gd TG TS M ≤ gd TG' TS M') ∧
      (∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
        IsCompletion TS TG lab TG' lab' →
          IsReconciliation TG' TS lab' M' → gd TG TS M ≤ gd TG' TS M') ∧
      IsSampLossCount TS TG lab (stdLossCount TG TS' MR) ∧
      (∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
        IsCompletion TS TG lab TG' lab' →
          IsReconciliation TG' TS lab' M' →
          gd TG TS M + stdLossCount TG TS' MR ≤ gd TG' TS M' + gl TG' TS M') ∧
      ∃ (Gs : Type*) (_ : Fintype Gs) (TGs : RootedBinTree Gs) (labs : Gs → S) (Ms : Gs → S),
        IsCompletion TS TG lab TGs labs ∧
          IsLCAReconciliation TGs TS labs Ms ∧
          gd TGs TS Ms = gd TG TS M ∧
          gl TGs TS Ms = stdLossCount TG TS' MR ∧
          (∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
            IsCompletion TS TG lab TG' lab' →
              IsReconciliation TG' TS lab' M' → gd TGs TS Ms ≤ gd TG' TS M') ∧
          ∀ (G' : Type*) [Fintype G'] (TG' : RootedBinTree G') (lab' : G' → S) (M' : G' → S),
            IsCompletion TS TG lab TG' lab' →
              IsReconciliation TG' TS lab' M' → gl TGs TS Ms ≤ gl TG' TS M'

end WantedExt.Biology.ComputationalBiology.IncompleteGeneTreeSamplingWanted
