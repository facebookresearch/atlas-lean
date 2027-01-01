/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.Digraph.SpanningArborescenceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Exact network counts by restoration from spanning trees -/

@[expose] public section

namespace PhylogeneticNetwork

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (IsNetwork)

private theorem fst_degrees {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    (degrees G v).1 = (G.parentsOf v).card := by
  change Nat.card {u : V // G.Adj u v} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Digraph.parentsOf]

/-- A finite simple digraph with decidable adjacency is tree-child when every vertex with
a child has a child of indegree one. On binary networks this includes both tree and leaf
children and applies to the root as well as to the other nonleaves.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def TreeChild {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, (∃ w, G.Adj v w) → ∃ w, G.Adj v w ∧ (degrees G w).1 = 1

/-- A digraph has no shortcut if no edge `u → v` can be replaced by an edge `u → w`
followed by a nonempty walk from `w` to `v`. In a DAG the latter is a path of total
length at least two. A normal binary network is tree-child and has no shortcut.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def ShortcutFree {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ ∃ w, G.Adj u w ∧ Relation.TransGen G.Adj w v

/-- For a finite simple digraph with decidable adjacency and a designated root `r`, the
number of nonroot vertices with indegree two. In a binary network these are exactly the
reticulations, since the root has indegree zero.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
noncomputable def reticulations {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) : ℕ :=
  (Finset.univ.filter (fun v : {v : V // v ≠ r} => (degrees G v.val).1 = 2)).card

/-- In any finite binary network at `r` with decidable equality and adjacency, retaining
one incoming edge at each reticulation produces precisely `2^k` distinct spanning trees
rooted at `r`, where `k` is the number of reticulations. Distinct edge choices are counted
as distinct subgraphs on the fixed vertex set, not up to isomorphism.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3, p. 263,
https://ajc.maths.uq.edu.au/v81.p257. -/
theorem card_spanning_skeletons {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : IsNetwork G r) :
    Nat.card {H : Digraph V // H ≤ G ∧ H.IsRootedTree r} = 2 ^ reticulations G r := by
  rw [Digraph.card_spanning_rootedTrees G r h.1]
  have eqv (v : {v : V // v ≠ r}) : (G.parentsOf v.val).card =
      if (degrees G v.val).1 = 2 then 2 else 1 := by
    rw [← fst_degrees]
    rcases h.2.2.2.2 v.val v.property with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  simp_rw [eqv]
  rw [Finset.prod_ite]
  simp [reticulations]

open Classical in
/-- On distinct vertex labels `Fin n`, with a distinguished root and `k` reticulations,
these are the binary tree-child networks if `normalOnly` is false and the normal networks
if it is true. The adjacency relation is simple. All vertex labels are fixed (the root is
not assigned a predetermined label); a binary network determines its root uniquely.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257, definitions of the vertex-labeled counts. -/
abbrev LabelledNetworks (normalOnly : Bool) (k n : ℕ) :=
  {p : Fin n × Digraph (Fin n) // IsNetwork p.2 p.1 ∧ reticulations p.2 p.1 = k ∧
    TreeChild p.2 ∧ (normalOnly = true → ShortcutFree p.2)}

/-- The rooted spanning tree shapes on the fixed distinct labels `Fin n`: a root `r` and
a directed arborescence on those labels, with every vertex reachable from `r`. No bound
on outdegree is built into the index; trees with outdegree above two have no binary
completions and hence contribute zero to the restoration sum.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3, p. 263,
https://ajc.maths.uq.edu.au/v81.p257; indexing by all arborescences is used here. -/
abbrev LabelledArborescences (n : ℕ) :=
  {p : Fin n × Digraph (Fin n) // p.2.IsRootedTree p.1}

private abbrev Completions (normalOnly : Bool) (k n : ℕ) (t : LabelledArborescences n) :=
  {g : LabelledNetworks normalOnly k n // g.val.1 = t.val.1 ∧ t.val.2 ≤ g.val.2}

private def exchange (b : Bool) (k n : ℕ) :
    (Σ g : LabelledNetworks b k n, {h : Digraph (Fin n) // h ≤ g.val.2 ∧ h.IsRootedTree g.val.1}) ≃
    (Σ t : LabelledArborescences n, Completions b k n t) where
  toFun x := ⟨⟨(x.1.val.1, x.2.val), x.2.property.2⟩, ⟨x.1, rfl, x.2.property.1⟩⟩
  invFun x := ⟨x.2.val, ⟨x.1.val.2, x.2.property.2, x.2.property.1.symm ▸ x.1.property⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨r, t⟩, ht⟩, ⟨⟨⟨s, g⟩, hg⟩, e, h⟩⟩
    change s = r at e
    subst s
    rfl

open Classical in
/-- **Exact restoration sum.** For every vertex count `n` and reticulation count `k`, for
vertex-labeled tree-child networks (`normalOnly = false`) or normal ones (`true`), multiply
the network count by `2^k`. The result is the sum over all rooted arborescences on `Fin n`
of the number of networks with the same root containing all the tree edges. This counts
actual graphs; the factor removes the two independent choices of incoming edge at each
reticulation. It also holds at `k=0` and when no graph of the requested size exists.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3 and §§4–5,
https://ajc.maths.uq.edu.au/v81.p257 (deletion and restoration of reticulation edges);
the uncontracted, double-counted finite sum is derived here. -/
theorem count_mul_pow_eq_skeleton_sum (normalOnly : Bool) (k n : ℕ) :
    Nat.card (LabelledNetworks normalOnly k n) * 2 ^ k =
      ∑ t : LabelledArborescences n,
        Nat.card {g : LabelledNetworks normalOnly k n //
          g.val.1 = t.val.1 ∧ t.val.2 ≤ g.val.2} := by
  classical
  have eqc := Nat.card_congr (exchange normalOnly k n)
  rw [Nat.card_sigma, Nat.card_sigma] at eqc
  have h (g : LabelledNetworks normalOnly k n) :
      Nat.card {T : Digraph (Fin n) // T ≤ g.val.2 ∧ T.IsRootedTree g.val.1} = 2^k := by
    rw [card_spanning_skeletons g.val.2 g.val.1 g.property.1, g.property.2.1]
  simpa only [h, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Fintype.card_eq_nat_card] using eqc

open Classical in
private noncomputable def addedEdges {n : ℕ} (g t : Digraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => g.Adj e.1 e.2 ∧ ¬ t.Adj e.1 e.2

/-- Add a finite set of directed arcs to a digraph on `Fin n` by union of adjacency
relations. Repeating an existing arc has no effect.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3,
https://ajc.maths.uq.edu.au/v81.p257 (restoration of incoming edges). -/
def restore {n : ℕ} (t : Digraph (Fin n)) (s : Finset (Fin n × Fin n)) :
    Digraph (Fin n) := ⟨fun u v => t.Adj u v ∨ (u,v) ∈ s⟩

private theorem restore_added {n : ℕ} (g t : Digraph (Fin n)) (sub : t ≤ g) :
    restore t (addedEdges g t) = g := by
  classical
  ext u v
  change t.Adj u v ∨ (u,v) ∈ addedEdges g t ↔ g.Adj u v
  simp only [addedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.elim (fun x => sub x) And.left,
    fun h => (em (t.Adj u v)).imp_right (And.intro h)⟩

private theorem added_restore {n : ℕ} (t : Digraph (Fin n)) (s : Finset (Fin n × Fin n))
    (disj : ∀ e ∈ s, ¬ t.Adj e.1 e.2) : addedEdges (restore t s) t = s := by
  classical
  apply Finset.ext
  rintro ⟨u,v⟩
  rw [addedEdges, Finset.mem_filter]
  change (u,v) ∈ Finset.univ ∧ (t.Adj u v ∨ (u,v) ∈ s) ∧ ¬t.Adj u v ↔ (u,v) ∈ s
  exact ⟨fun h => h.2.1.resolve_left h.2.2, fun h => ⟨Finset.mem_univ _, Or.inr h, disj _ h⟩⟩

open Classical in
private theorem card_added {n : ℕ} (g t : Digraph (Fin n)) (r : Fin n)
    (bg : IsNetwork g r) (ht : t.IsRootedTree r) (sub : t ≤ g) :
    (addedEdges g t).card = reticulations g r := by
  classical
  have root : g.parentsOf r = ∅ :=
    Finset.card_eq_zero.mp ((fst_degrees g r).symm.trans bg.2.2.1)
  have split : ↥(addedEdges g t) ≃
      Σ v : {v : Fin n // v ≠ r}, ↥(g.parentsOf v.val \ t.parentsOf v.val) :=
    { toFun := fun ⟨⟨u,v⟩, h⟩ => by
        have h' : g.Adj u v ∧ ¬t.Adj u v := (Finset.mem_filter.mp h).2
        have hv : v ≠ r := by
          rintro rfl
          have hh := Digraph.mem_parentsOf.mpr h'.1
          rw [root] at hh
          exact Finset.notMem_empty _ hh
        exact ⟨⟨v,hv⟩, ⟨u, Finset.mem_sdiff.mpr
          ⟨Digraph.mem_parentsOf.mpr h'.1, fun h => h'.2 (Digraph.mem_parentsOf.mp h)⟩⟩⟩
      invFun := fun ⟨v,u⟩ => ⟨(u.val,v.val), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Digraph.mem_parentsOf.mp (Finset.mem_sdiff.mp u.property).1,
          fun h => (Finset.mem_sdiff.mp u.property).2 (Digraph.mem_parentsOf.mpr h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have each (v : {v : Fin n // v ≠ r}) : Nat.card ↥(g.parentsOf v.val \ t.parentsOf v.val) =
      if (degrees g v.val).1 = 2 then 1 else 0 := by
    have h1 : (t.parentsOf v.val).card = 1 := by
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simpa only [Digraph.mem_parentsOf] using ht.2.2.1 v.val v.property
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (fun u hu => Digraph.mem_parentsOf.mpr (sub
        (Digraph.mem_parentsOf.mp hu))), h1]
    rw [← fst_degrees]
    rcases bg.2.2.2.2 v.val v.property with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card, Nat.card_congr split, Nat.card_sigma]
  simp_rw [each]
  rw [Finset.sum_ite]
  simp [reticulations]

open Classical in
/-- For a rooted arborescence on `Fin n`, restore exactly `k` arcs by choosing a `k`-element
set of ordered vertex pairs disjoint from its edges. Count only the choices whose union
with the arborescence is binary at the same root and tree-child; when `normalOnly` is true,
require that union also to have no shortcut. No network count occurs in this definition.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3, p. 263,
https://ajc.maths.uq.edu.au/v81.p257 (restoration of the deleted directed edges). -/
noncomputable def restorationCount (normalOnly : Bool) (k : ℕ) {n : ℕ}
    (t : LabelledArborescences n) : ℕ :=
  Nat.card {s : Finset (Fin n × Fin n) // s.card = k ∧ (∀ e ∈ s, ¬t.val.2.Adj e.1 e.2) ∧
    let g := restore t.val.2 s
    IsNetwork g t.val.1 ∧ TreeChild g ∧ (normalOnly = true → ShortcutFree g)}

private theorem restoration_eq (b : Bool) (k n : ℕ) (t : LabelledArborescences n) :
    restorationCount b k t = Nat.card (Completions b k n t) := by
  classical
  apply Nat.card_congr
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨s, hk, hd, hbin, htc, hn⟩
    let g := restore t.val.2 s
    have hsub : t.val.2 ≤ g := fun _ _ h => Or.inl h
    have rcount := card_added g t.val.2 t.val.1 hbin t.property hsub
    rw [added_restore _ _ hd, hk] at rcount
    exact ⟨⟨(t.val.1,g), hbin, rcount.symm, htc, hn⟩, rfl, hsub⟩
  · rintro ⟨⟨⟨r,g⟩, hb, hk, htc, hn⟩, e, hs⟩
    change r = t.val.1 at e
    subst r
    refine ⟨addedEdges g t.val.2, (card_added g _ _ hb t.property hs).trans hk,
      fun x hx => (Finset.mem_filter.mp hx).2.2, ?_⟩
    change IsNetwork (restore _ _) _ ∧ TreeChild (restore _ _) ∧
      (b = true → ShortcutFree (restore _ _))
    rw [restore_added g _ hs]
    exact ⟨hb, htc, hn⟩
  · rintro ⟨s, _, hd, _⟩
    exact Subtype.ext (added_restore _ s hd)
  · rintro ⟨⟨⟨r,g⟩, _⟩, e, hs⟩
    change r = t.val.1 at e
    subst r
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (restore_added g _ hs)))

open Classical in
/-- **Exact count by choosing `k` extra arcs on labeled trees.** For any `n,k`, the number
of vertex-labeled binary tree-child networks on `Fin n` with `k` reticulations (`false`),
or the number of normal such networks (`true`), is the sum of `restorationCount` over
rooted arborescences on `Fin n`, divided by `2^k`. Each summand counts `k`-subsets of
ordered vertex pairs, not networks. The division is exact since each network has two
choices at each of its `k` reticulations. No asymptotic or large-size hypothesis is needed.

Sources: derived from the construction of Fuchs, Gittenberger and Mansouri, Australas.
J. Combin. 81 (2021), §3 and §§4–5, https://ajc.maths.uq.edu.au/v81.p257; this
uncontracted finite sum does not require the classification of the sparsened skeletons. -/
theorem vertex_count_by_arc_restoration (normalOnly : Bool) (k n : ℕ) :
    Nat.card (LabelledNetworks normalOnly k n) =
      (∑ t : LabelledArborescences n, restorationCount normalOnly k t) / 2^k := by
  classical
  simp_rw [restoration_eq]
  rw [← count_mul_pow_eq_skeleton_sum]
  exact (Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))).symm

private theorem adj_of_induced_id {V : Type*} (G : Digraph V) (p : Equiv.Perm V)
    (hp : p ∈ Equiv.Perm.inducedOn G.Adj id) : ∀ a b, G.Adj (p a) (p b) ↔ G.Adj a b := by
  obtain ⟨g, hg, hi⟩ := hp
  have e : g = p := Equiv.ext hi
  exact e ▸ hg

private theorem restrict_injective {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hD : G.IsAcyclic) (hT : TreeChild G) (p q : Equiv.Perm V)
    (hp : ∀ a b, G.Adj (p a) (p b) ↔ G.Adj a b) (hq : ∀ a b, G.Adj (q a) (q b) ↔ G.Adj a b)
    (hl : ∀ v ∈ G.leaves, p v = q v) : p = q := by
  classical
  have flipA : (Digraph.mk (flip G.Adj)).IsAcyclic := fun v h => hD v (Relation.transGen_swap.1 h)
  apply Equiv.ext
  intro v
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp flipA).induction with
  | h v ih =>
    by_cases hv : ∃ w, G.Adj v w
    · obtain ⟨w, hvw, hw⟩ := hT v hv
      obtain ⟨_, _, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp
        ((fst_degrees G w).symm.trans hw)
      have eqw : p w = q w := ih w hvw
      have e : G.Adj (p.symm (q v)) w := by
        apply (hp _ _).mp
        rw [p.apply_symm_apply, eqw]
        exact (hq _ _).mpr hvw
      have z := (unique v (Digraph.mem_parentsOf.mpr hvw)).trans
        (unique _ (Digraph.mem_parentsOf.mpr e)).symm
      simpa only [Equiv.apply_symm_apply] using congrArg p z
    · exact hl v (Digraph.mem_leaves.mpr fun w h => hv ⟨w, h⟩)

private def restrictToLeaves {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (p : Equiv.Perm.inducedOn G.Adj (id : V → V)) :
    Equiv.Perm.inducedOn G.Adj (Subtype.val : ↥G.leaves → V) := by
  have hep := adj_of_induced_id G p.val p.property
  have hl (v : V) : v ∈ G.leaves ↔ p.val v ∈ G.leaves := by
    simp only [Digraph.mem_leaves]
    constructor
    · intro h w hw
      obtain ⟨z, rfl⟩ := p.val.surjective w
      exact h z ((hep _ _).1 hw)
    · intro h w hw
      exact h (p.val w) ((hep _ _).2 hw)
  exact ⟨p.val.subtypeEquiv hl, p.val, hep, fun _ => rfl⟩

/-- On a finite acyclic tree-child digraph with decidable adjacency, the vertex and leaf
labelings of its fixed unlabeled shape satisfy `n! · L = ℓ! · V`, where `L` counts distinct
leaf labelings, `V` distinct vertex labelings, `n` is the number of vertices, and `ℓ` the
number of leaves. Both counts are cosets of the corresponding induced permutation group.
Every nonleaf has a child with a unique parent, so an automorphism fixing all leaves fixes
all vertices by induction from the sinks. In particular this applies to normal networks.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), pp. 259–260,
https://ajc.maths.uq.edu.au/v81.p257 (vertex/leaf factorial conversion); the per-shape
argument for finite acyclic tree-child digraphs is derived here. -/
theorem factorial_mul_leafLabellings {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hD : G.IsAcyclic) (hT : TreeChild G) :
    (Fintype.card V).factorial * Nat.card ((Equiv.Perm ↥G.leaves) ⧸
        Equiv.Perm.inducedOn G.Adj (Subtype.val : ↥G.leaves → V)) =
      (Fintype.card ↥G.leaves).factorial * Nat.card ((Equiv.Perm V) ⧸
        Equiv.Perm.inducedOn G.Adj (id : V → V)) := by
  have bij : Function.Bijective (restrictToLeaves G) := by
    constructor
    · intro p q h
      apply Subtype.ext
      apply restrict_injective G hD hT p.val q.val
        (adj_of_induced_id G p.val p.property) (adj_of_induced_id G q.val q.property)
      intro v hv
      exact congrArg (fun z => ((z : Equiv.Perm ↥G.leaves) ⟨v,hv⟩).val) (congrArg Subtype.val h)
    · rintro ⟨p, g, hg, hi⟩
      refine ⟨⟨g, g, hg, fun _ => rfl⟩, Subtype.ext (Equiv.ext fun x => Subtype.ext (hi x))⟩
  have e := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [← Equiv.Perm.card_labellings_mul_card_inducedOn G.Adj (id : V → V),
    ← Equiv.Perm.card_labellings_mul_card_inducedOn G.Adj (Subtype.val : ↥G.leaves → V), e]
  ac_rfl

end PhylogeneticNetwork
