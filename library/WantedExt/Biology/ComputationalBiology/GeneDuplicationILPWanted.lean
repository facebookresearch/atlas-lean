/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.GeneDuplicationTriples

/-!
# An integer linear programme for gene duplication

The matrix block is specified by the conditions on its columns, independently of the choice
of auxiliary variables for linearising them. A triple variable is indexed by a three-set and
its outgroup: the other two taxa form the cherry. The constraints use all gene triples; the
last part of the statement gives the smaller set of tests for each duplication variable.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.GeneDuplicationILP

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

noncomputable section

variable {X ι : Type*} [Fintype X] [Fintype ι]

open Classical in
def triples (G : ι → GeneTree X) : Finset (Finset X) :=
  Finset.univ.filter fun q => q.card = 3 ∧ ∃ i, ∀ x ∈ q, ∃ l, (G i).label l = x

open Classical in
def internal (g : GeneTree X) : Finset g.V :=
  Finset.univ.filter fun u => ¬ g.tree.IsLeaf u

abbrev Column (X : Type*) [Fintype X] := Fin (2 * Fintype.card X - 1)

structure Assignment (G : ι → GeneTree X) where
  M : X → Column X → Bool
  T : (q : ↥(triples G)) → ↥q.val → Bool
  D : (i : ι) → ↥(internal (G i)) → Bool

def column (M : X → Column X → Bool) (p : Column X) : Finset X :=
  Finset.univ.filter fun x => M x p

open Classical in
def clusters (S : SpeciesTree X) : Finset (Finset X) :=
  Finset.univ.image fun u => Finset.univ.filter fun x => (S.leaf x).val ∈ leafCluster S.tree u

open Classical in
def Requires (g : GeneTree X) (u : g.V) (q : Finset X) (z : X) : Prop :=
  ∃ a b c : {v // g.tree.IsLeaf v}, TripAt g.tree u ⟨a.val, b.val, c.val⟩ ∧
    q = {g.label a, g.label b, g.label c} ∧ z = g.label c

variable {G : ι → GeneTree X}

open Classical in
def Assignment.Feasible (P : Assignment G) : Prop :=
  Function.Injective (column P.M) ∧ IsHierarchy Finset.univ (Finset.univ.image (column P.M)) ∧
  (∀ q, (∑ z, ((P.T q z).toNat : ℤ)) = 1 ∧ ∀ z p,
    (∑ x ∈ q.val.erase z.val, ((P.M x p).toNat : ℤ)) - (P.M z.val p).toNat - 1 ≤
      ((P.T q z).toNat : ℤ)) ∧
  ∀ i u q z, Requires (G i) u.val q.val z.val →
    1 - ((P.T q z).toNat : ℤ) ≤ ((P.D i u).toNat : ℤ)

def Assignment.cost (P : Assignment G) : ℤ :=
  ∑ i, ∑ u, ((P.D i u).toNat : ℤ)

def Assignment.Optimal (P : Assignment G) : Prop :=
  P.Feasible ∧ ∀ Q : Assignment G, Q.Feasible → P.cost ≤ Q.cost

def LCAFamily (G : ι → GeneTree X) (S : SpeciesTree X) (R : (i : ι) → (G i).V → S.V) : Prop :=
  ∀ i, IsLCAReconciliation (G i).tree S.tree (leafMap (G i) S) (R i)

structure Anchors (g : GeneTree X) (u : g.V) where
  v : g.V
  w : g.V
  hv : v ∈ g.tree.children u
  hw : w ∈ g.tree.children u
  distinct : v ≠ w
  a : g.V
  b : g.V
  ha : a ∈ leafCluster g.tree w
  hb : b ∈ leafCluster g.tree v

open Classical in
def Anchors.tests {g : GeneTree X} {u : g.V} (A : Anchors g u) : Finset (Triplet g.V) :=
  ((leafCluster g.tree A.v).erase A.b).image (fun x => ⟨x, A.b, A.a⟩) ∪
    ((leafCluster g.tree A.w).erase A.a).image (fun z => ⟨z, A.a, A.b⟩)

open Classical in
/-- **Integer linear programme for gene duplication.** Take a finite family of $k$ rooted
binary gene trees, each with leaves injectively labelled from $n$ taxa. A species tree is
rooted and binary with one leaf per taxon. Its possible cluster families are precisely the
binary hierarchies: $2n-1$ nonempty, pairwise nested or disjoint sets including all singletons
and the full set. The binary matrix $M$ lists these sets in distinct columns.

For each of the $m$ three-sets occurring in some gene tree, the three binary $T$ variables
sum to one. For outgroup $z$ and remaining taxa $x,y$, each column $p$ imposes
$T \ge M(x,p)+M(y,p)-M(z,p)-1$, so $T$ indicates display of $xy|z$. At each internal gene
node $u$, impose $D(u) \ge 1-T$ for every gene triple with least common ancestor $u$.
Minimising the sum of the binary $D$ has a solution exactly when there is at least one taxon.
Every optimum encodes a species tree attaining both the minimum number of triple-inconsistent
nodes and the minimum duplication count under LCA reconciliation, each equal to that sum.

There are $3m$ triple variables, at most $6nm$ triple constraints and at most $kn$ duplication
variables. For children $v,w$ of $u$, fix any leaves $b$ below $v$ and $a$ below $w$. The
node is triple-inconsistent exactly when some $xb|a$ or $za|b$ is absent from the species
tree, with $x$ another leaf below $v$ or $z$ another leaf below $w$. These tests use at most
$n$ triples per node and at most $kn^2$ duplication constraints in total.

Source: [W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca and O. Eulenstein,
*An ILP solution for the gene duplication problem*, BMC Bioinformatics 12 (Suppl 1), S14 (2011)
(Definitions 7–8, Theorem 2 and the ILP formulation section) (not read; unverified)][chang2011ilp].
-/
theorem_wanted geneDuplication_ilp (G : ι → GeneTree X) :
    let n := Fintype.card X
    let k := Fintype.card ι
    let m := (triples G).card
    let t := ∑ q ∈ triples G, q.card
    (∀ H : Finset (Finset X),
      (IsBinaryHierarchy Finset.univ H ↔ IsHierarchy Finset.univ H ∧ H.card + 1 = 2 * n) ∧
      (IsBinaryHierarchy Finset.univ H ↔ ∃ S : SpeciesTree X, clusters S = H)) ∧
    (∀ P : Assignment G, P.Feasible → ∀ q z (x y : X), q.val = {x, y, z.val} →
      (P.T q z = true ↔ DisplaysTriplet (Finset.univ.image (column P.M)) ⟨x, y, z.val⟩)) ∧
    ((∃ P : Assignment G, P.Optimal) ↔ Nonempty X) ∧
    (∀ P : Assignment G, P.Optimal → ∃ S : SpeciesTree X,
      Finset.univ.image (column P.M) = clusters S ∧
      P.cost = tripleInconsistencyCost G S ∧
      (∀ S' : SpeciesTree X, P.cost ≤ tripleInconsistencyCost G S') ∧
      (∃ R, LCAFamily G S R ∧ P.cost = duplicationCost G S R) ∧
      ∀ (S' : SpeciesTree X) R', LCAFamily G S' R' → P.cost ≤ duplicationCost G S' R') ∧
    t = 3 * m ∧ t * Fintype.card (Column X) + m ≤ 6 * n * m ∧
    (∑ i, (internal (G i)).card) ≤ k * n ∧
    (∀ i, ∀ u ∈ internal (G i), Nonempty (Anchors (G i) u) ∧ ∀ A : Anchors (G i) u,
      A.tests.card ≤ n ∧ (∀ r ∈ A.tests, TripAt (G i).tree u r) ∧
      ∀ S : SpeciesTree X, IsTripleInconsistent (G i) S u ↔
        ∃ r ∈ A.tests, ¬ DisplaysTriplet (leafClusters S.tree)
          ⟨leafMap (G i) S r.x, leafMap (G i) S r.y, leafMap (G i) S r.z⟩) ∧
    ∀ A : (i : ι) → (u : ↥(internal (G i))) → Anchors (G i) u.val,
      (∑ i, ∑ u, (A i u).tests.card) ≤ k * n ^ 2

end

end WantedExt.Biology.ComputationalBiology.GeneDuplicationILP
