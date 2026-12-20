/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace WantedExt.Biology.RFOptimalRefinementWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

/-- A finite unrooted singly-labelled phylogenetic tree, with no degree-two vertices.
The labels are exactly the leaves; unresolved internal vertices may have degree above three. -/
structure PhyloTree (X : Type) : Type 1 where
  V : Type
  [fintype : Fintype V]
  G : SimpleGraph V
  [decRel : DecidableRel G.Adj]
  isTree : G.IsTree
  label : X ≃ {v : V // G.degree v = 1}
  internal_degree : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v

attribute [instance] PhyloTree.fintype PhyloTree.decRel

/-- Binary trees have degree three at every internal vertex. -/
def PhyloTree.IsBinary {X : Type} (T : PhyloTree X) : Prop :=
  ∀ v, T.G.degree v ≠ 1 → T.G.degree v = 3

/-- Equality of labelled topologies, allowing a change of vertex names. -/
def PhyloTree.Iso {X : Type} (T U : PhyloTree X) : Prop :=
  ∃ e : T.G ≃g U.G, ∀ x, e (T.label x) = U.label x

/-- Both orientations of every edge bipartition, including pendant edges. -/
noncomputable def edgeSides {X : Type} [Fintype X] [DecidableEq X]
    (T : PhyloTree X) : Finset (Finset X) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun e : T.V × T.V => T.G.Adj e.1 e.2).image
    fun e => Finset.univ.filter fun x =>
      T.G.dist (T.label x) e.2 < T.G.dist (T.label x) e.1

/-- The non-trivial bipartitions of the restriction to the taxa embedded by `ι`.
Each is stored by its side excluding `a`. Taking a finset image merges splits duplicated by
suppressing degree-two vertices in the minimal subtree spanning the retained leaves. -/
noncomputable def restrictedSplits {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (T : PhyloTree X) (ι : Y ↪ X) (a : Y) :
    Finset (Finset Y) := by
  classical
  exact ((edgeSides T).image fun A => Finset.univ.filter fun y => ι y ∈ A).filter
    fun A => a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card

/-- Non-trivial bipartitions, counted once, of a tree on its full leaf set. -/
noncomputable def splits {X : Type} [Fintype X] [DecidableEq X]
    (T : PhyloTree X) (a : X) : Finset (Finset X) :=
  restrictedSplits T (Function.Embedding.refl X) a

/-- Refinement preserves every non-trivial bipartition of the original tree. -/
noncomputable def Refines {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (B t : PhyloTree X) : Prop :=
  splits t a ⊆ splits B a

/-- For two finite split sets, the Robinson–Foulds distance is the number of splits that belong
to exactly one of them. -/
def rfDistance {X : Type} [DecidableEq X] (F H : Finset (Finset X)) : ℕ :=
  (F ∆ H).card

/-- A binary refinement minimizing RF distance among all binary refinements of `t`. -/
noncomputable def IsOptimal {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (t : PhyloTree X) (F : Finset (Finset X)) (B : PhyloTree X) : Prop :=
  B.IsBinary ∧ Refines a B t ∧
    ∀ D : PhyloTree X, D.IsBinary → Refines a D t →
      rfDistance (splits B a) F ≤ rfDistance (splits D a) F

/-- The target bipartitions compatible with every bipartition of the unresolved tree. -/
noncomputable def compatibleTargetSplits {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (t : PhyloTree X) (F : Finset (Finset X)) : Finset (Finset X) := by
  classical
  exact F.filter fun A => ∀ D ∈ splits t a, Compatible A D

/-- RF-optimal refinement adds all compatible target bipartitions. For finite singly-labelled
unrooted phylogenetic trees `T` on `X` and possibly non-binary `t` on `R ⊆ X`, let `F` be the
non-trivial bipartitions of `T|R`, with degree-two vertices suppressed, and `C₀` those compatible
with `t`. The union `C(t) ∪ C₀` is pairwise compatible and determines a unique labelled topology
`t'`. A binary refinement of `t` is RF-optimal iff it contains `C₀`, equivalently iff it refines
`t'`. Binary refinements of `t'` exist, and every such refinement is optimal. The optimum is
unique up to label-preserving graph isomorphism iff `t'` is binary. The taxon `a` only chooses
one side of each bipartition and does not impose a rooting on any tree.

Source: S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru and T. Warnow,
"Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular
Biology 15:1 (2020), "TRACTION algorithm", Step 1, Theorem 1 and Corollary 1,
https://doi.org/10.1186/s13015-019-0161-8. -/
public theorem_wanted rfOptimalRefinement_iff_contains_compatibleSplits
    (X : Type) [Fintype X] [DecidableEq X] (R : Finset X)
    (T : PhyloTree X) (t : PhyloTree R) (a : R) :
    let F := restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a
    let C₀ := compatibleTargetSplits a t F
    let C := splits t a ∪ C₀
    (∀ A ∈ C, ∀ D ∈ C, Compatible A D) ∧
    ∃ t' : PhyloTree R,
      splits t' a = C ∧
      (∀ U : PhyloTree R, splits U a = C → t'.Iso U) ∧
      (∀ B : PhyloTree R, B.IsBinary → Refines a B t →
        (IsOptimal a t F B ↔ C₀ ⊆ splits B a) ∧
        (C₀ ⊆ splits B a ↔ Refines a B t')) ∧
      (∃ B : PhyloTree R, B.IsBinary ∧ Refines a B t') ∧
      (∀ B : PhyloTree R, B.IsBinary → Refines a B t' → IsOptimal a t F B) ∧
      ((∃ B : PhyloTree R, IsOptimal a t F B ∧
        ∀ D : PhyloTree R, IsOptimal a t F D → B.Iso D) ↔ t'.IsBinary)

end WantedExt.Biology.RFOptimalRefinementWanted
