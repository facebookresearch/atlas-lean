/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation

/-! # Cherry picking on finite phylogenetic networks

We represent a simple directed network by its finite set of arcs. The vertices are their
endpoints. A leaf's name is its taxon label; picking a pair splices arcs rather than moving
labels. Contraction identifies the two endpoints, taking the union of their neighborhoods.
-/

@[expose] public section

namespace Phylogenetics.CherryCover

variable {V : Type*} [DecidableEq V]

/-- The children of `u` are the heads of the arcs with tail `u`.
Hypotheses: `G` is a finite set of directed arcs on `V`; `u` is a vertex name.
Sources: van Iersel et al., Adv. Appl. Math. 129 (2021), 102222, p. 4, §2. -/
def children (G : Finset (V × V)) (u : V) : Finset V :=
  (G.filter fun e => e.1 = u).image Prod.snd

/-- The parents of `v` are the tails of the arcs with head `v`.
Hypotheses: `G` is a finite set of directed arcs on `V`; `v` is a vertex name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def parents (G : Finset (V × V)) (v : V) : Finset V :=
  (G.filter fun e => e.2 = v).image Prod.fst

/-- A finite, simple, planted phylogenetic network: its arcs increase in some natural-valued
rank; its root has no parent and one child; every other endpoint is a leaf (one parent and no
children), a tree vertex (one parent and at least two children), or a reticulation (at least two
parents and one child). Leaf names serve as taxon labels.
Hypotheses: `G` is a finite arc set on `V`; `ρ` is the distinguished root name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, pp. 3–4, §2. -/
def IsNetwork (ρ : V) (G : Finset (V × V)) : Prop :=
  (∃ rank : V → ℕ, ∀ e ∈ G, rank e.1 < rank e.2) ∧
  (parents G ρ).card = 0 ∧ (children G ρ).card = 1 ∧
  ∀ v ∈ (G.image Prod.fst ∪ G.image Prod.snd).erase ρ,
    ((parents G v).card = 1 ∧ (children G v).card ≠ 1) ∨
    (2 ≤ (parents G v).card ∧ (children G v).card = 1)

/-- Suppress a vertex of indegree and outdegree one by splicing its parent to its child;
leave the graph unchanged at any other degree pair.
Hypotheses: `G` is a finite arc set; `v` is a vertex name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 10, §2.2. -/
def suppress (G : Finset (V × V)) (v : V) : Finset (V × V) :=
  if (parents G v).card = 1 ∧ (children G v).card = 1 then
    (G.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪ (parents G v).product (children G v)
  else G

/-- All effective picks, recorded as the two incoming leaf arcs in their picking order. Their
heads must be distinct sinks; either their tails coincide, or the second tail is a parent of
the first and the first tail is a reticulation.
Hypotheses: `G` is a finite arc set of a simple phylogenetic network.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 11, §2.2. -/
def picks (G : Finset (V × V)) : Finset ((V × V) × (V × V)) :=
  let stems := G.filter fun e => (children G e.2).card = 0
  (stems.product stems).filter fun (e, f) => e.2 ≠ f.2 ∧
    (e.1 = f.1 ∨ (2 ≤ (parents G e.1).card ∧ (f.1, e.1) ∈ G))

/-- Apply a pick specified by the incoming leaf arcs: delete the first leaf arc of an ordinary
cherry, or the middle arc of a reticulated cherry, and suppress resulting unary parents.
Hypotheses: the ordered pair `(e, f)` belongs to `picks G` for the picking interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 11, §2.2. -/
def pick (G : Finset (V × V)) (e f : V × V) : Finset (V × V) :=
  if e.1 = f.1 then suppress (G.erase e) e.1
  else suppress (suppress (G.erase (f.1, e.1)) e.1) f.1

/-- Orchardness means that finitely many effective ordered picks reach the planted single-leaf
**tree**: the entire terminal arc set is `{(ρ, x)}` for some `x ≠ ρ`. A network with one leaf
but additional arcs is not itself terminal. Ineffective pairs can be omitted from any sequence.
Hypotheses: `ρ` is the planted root and the input arc set represents a phylogenetic network.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definition 2.16 and the
induction basis of Theorem 4.3. -/
inductive Orchard (ρ : V) : Finset (V × V) → Prop where
  | leaf (x : V) (different : ρ ≠ x) : Orchard ρ {(ρ, x)}
  | step {G : Finset (V × V)} {e f : V × V} (legal : (e, f) ∈ picks G)
      (rest : Orchard ρ (pick G e f)) : Orchard ρ G

/-- Contract the arc `u → v`, using `u` for the new vertex name. Parallel arcs that result
from taking the unions of the parent and child sets are a single arc.
Hypotheses: `u → v` is an internal arc for the network-contraction interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def contract (G : Finset (V × V)) (u v : V) : Finset (V × V) :=
  let f := fun w => if w = v then u else w
  (G.erase (u, v)).image fun e => (f e.1, f e.2)

/-- A legal contraction with specified endpoints: the arc exists, does not leave the root,
and does not enter a leaf. The output uses the tail's name for the identified vertex.
Hypotheses: `ρ` is the planted root; `G` is a simple phylogenetic network's arc set.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def InternalArc (ρ : V) (G : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ G ∧ u ≠ ρ ∧ 0 < (children G v).card

private def binaryExample : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 8), (2, 3), (2, 4), (3, 8), (3, 5),
   (4, 9), (4, 7), (5, 11), (5, 7), (8, 9), (9, 10), (7, 12)}

private def firstContraction := contract binaryExample 2 4
private def secondContraction := contract firstContraction 3 5
private def contractedExample : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 8), (2, 3), (2, 9), (3, 8), (3, 11), (3, 12), (8, 9), (9, 10)}

private theorem not_orchard_of_stuck {ρ : V} {G : Finset (V × V)}
    (hsize : G.card ≠ 1) (hstuck : picks G = ∅) : ¬ Orchard ρ G := by
  intro h
  cases h with
  | leaf => simp at hsize
  | step legal _ => simp [hstuck] at legal

private theorem not_orchard_contracted : ¬ Orchard 0 contractedExample := by
  have hm : picks contractedExample = {((3, 11), (3, 12)), ((3, 12), (3, 11))} := by decide
  have hs : contractedExample.card ≠ 1 := by decide
  intro h
  generalize hG : contractedExample = G at h
  cases h with
  | leaf x _ => simp [hG] at hs
  | step legal rest =>
    rw [← hG, hm] at legal
    rw [← hG] at rest
    simp only [Finset.mem_insert, Finset.mem_singleton] at legal
    rcases legal with h | h
    all_goals
      cases h
      exact not_orchard_of_stuck (by decide) (by decide) rest

set_option maxRecDepth 16000 in
/-- A binary orchard network on three leaves admits three internal contractions, through
phylogenetic networks on the same leaves, to a non-orchard network. In the quotient the only
legal first picks are the two orders of the cherry on `11` and `12`. Either order leaves exactly
two leaves (`10` and the retained cherry leaf) and no legal pick, so even a terminal convention
allowing any one-leaf network cannot succeed. The last contraction is from a tree vertex to a
reticulation, as allowed by the published definition of a binary resolution.
Hypotheses: none. The root is `0`, and the taxon labels are the leaf names `10`, `11`, `12`.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4 (contractions and
resolutions), Definition 2.16, and Lemma 4.4 (the implication tested). -/
theorem exists_binary_orchard_resolution_of_non_orchard :
    ∃ M N : Finset (ℕ × ℕ), IsNetwork 0 M ∧
      (∀ v ∈ M.image Prod.fst ∪ M.image Prod.snd,
        (parents M v).card + (children M v).card ≤ 3) ∧ Orchard 0 M ∧
      (let P := contract M 2 4; let Q := contract P 3 5
       InternalArc 0 M 2 4 ∧ IsNetwork 0 P ∧ InternalArc 0 P 3 5 ∧ IsNetwork 0 Q ∧
       InternalArc 0 Q 3 7 ∧ 2 ≤ (children Q 3).card ∧ 2 ≤ (parents Q 7).card ∧
       contract Q 3 7 = N ∧ ∀ G ∈ [M, P, Q, N],
         G.image Prod.snd \ G.image Prod.fst = {10, 11, 12}) ∧
      IsNetwork 0 N ∧ picks N = {((3, 11), (3, 12)), ((3, 12), (3, 11))} ∧
      (∀ m ∈ picks N,
        let H := pick N m.1 m.2
        let leaves := H.image Prod.snd \ H.image Prod.fst
        leaves = {10, m.2.2} ∧ leaves.card = 2 ∧ picks H = ∅) ∧ ¬ Orchard 0 N := by
  refine ⟨binaryExample, contractedExample, ?_, ?_, ?_, ?_, ?_, by decide, ?_,
    not_orchard_contracted⟩
  · exact ⟨⟨id, by decide⟩, by decide⟩
  · decide
  · apply Orchard.step (e := (7, 12)) (f := (5, 11)) (by decide)
    apply Orchard.step (e := (9, 10)) (f := (4, 12)) (by decide)
    apply Orchard.step (e := (8, 10)) (f := (3, 11)) (by decide)
    apply Orchard.step (e := (2, 11)) (f := (2, 12)) (by decide)
    apply Orchard.step (e := (1, 10)) (f := (1, 12)) (by decide)
    exact Orchard.leaf 12 (by decide)
  · exact ⟨by unfold InternalArc; decide, ⟨⟨id, by decide⟩, by decide⟩,
      by unfold InternalArc; decide, ⟨⟨id, by decide⟩, by decide⟩,
      by unfold InternalArc; decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨id, by decide⟩, by decide⟩
  · decide

/-- A proposed cherry cover in coordinates that do not name the parallel copies: `ordinary`
records (parent, unordered endpoint pair), and `middle` records the middle arc of each
reticulated shape. At a middle arc `(t,r)`, `free (t,r)` is the free endpoint. The other
endpoint is the unique child of `r`. Values of `free` off `middle` are ignored.
Hypotheses: no validity assumptions are imposed on these data; see `IsCover`.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, §§2.1, 2.1.3. -/
structure CoverData (V : Type*) where
  ordinary : Finset (V × Finset V)
  middle : Finset (V × V)
  free : V × V → V

/-- A cherry cover of the bulged network, up to permutations of parallel copies. Ordinary
shapes have two distinct children and use no middle edge. A middle arc enters a reticulation
and has a free arc ending at a child distinct from the lower endpoint. At a vertex with `k`
parents exactly `k-1` parents contribute a middle arc: assign the `k-1` outgoing copies
bijectively to those distinct middle arcs. Every other arc out of a tree vertex must occur
in an ordinary shape or as a free arc. Thus middle arcs and reticulation-outgoing copies
are used exactly once, but ordinary and free arcs may overlap.
Hypotheses: `ρ` and `G` describe a phylogenetic network for the geometric interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definitions 2.4 and 2.10. -/
def IsCover (ρ : V) (G : Finset (V × V)) (P : CoverData V) : Prop :=
  (∀ a ∈ P.ordinary, a.2.card = 2 ∧ ∀ y ∈ a.2, (a.1, y) ∈ G ∧ (a.1, y) ∉ P.middle) ∧
  (∀ m ∈ P.middle, m ∈ G ∧ 2 ≤ (parents G m.2).card ∧
    (m.1, P.free m) ∈ G ∧ (m.1, P.free m) ∉ P.middle ∧ P.free m ∉ children G m.2) ∧
  (∀ r ∈ G.image Prod.snd, (parents P.middle r).card = (parents G r).card - 1) ∧
  ∀ e ∈ G, e.1 ≠ ρ → 2 ≤ (children G e.1).card → e ∉ P.middle →
    (∃ a ∈ P.ordinary, a.1 = e.1 ∧ e.2 ∈ a.2) ∨
    ∃ m ∈ P.middle, m.1 = e.1 ∧ P.free m = e.2

/-- The endpoint and internal vertex sets of the shapes, in that order.
Hypotheses: `P` is a cover of the finite network `G` for the shape interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, §2.1 and Definition 2.13. -/
def profiles (G : Finset (V × V)) (P : CoverData V) : Finset (Finset V × Finset V) :=
  P.ordinary.image (fun a => (a.2, {a.1})) ∪ P.middle.image fun m =>
    (insert (P.free m) (children G m.2), {m.1, m.2})

/-- A cherry cover admitting a natural-valued rank that strictly decreases whenever a shape's
endpoint is internal to another shape. For a finite dependency graph this is acyclicity.
Hypotheses: `ρ` and `G` are the root and arc set of the network; `P` gives the shapes.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definition 2.13. -/
def IsAcyclicCover (ρ : V) (G : Finset (V × V)) (P : CoverData V) : Prop :=
  IsCover ρ G P ∧ ∃ rank : Finset V × Finset V → ℕ,
    ∀ a ∈ profiles G P, ∀ b ∈ profiles G P, (a.1 ∩ b.2).Nonempty → rank b < rank a

private def star : Finset (ℕ × ℕ) := {(0, 1), (1, 2), (1, 3), (1, 4)}
private def starCover : CoverData ℕ := ⟨{(1, {2, 3}), (1, {2, 4})}, ∅, Prod.fst⟩
private def repairedStarCover : CoverData ℕ := ⟨{(1, {3, 4})}, ∅, Prod.fst⟩

/-- The three-leaf star has an acyclic cover consisting of the two lowest shapes `ab, ac`.
Picking `(a,b)` is legal. The reduced network has an acyclic cover `bc`, but no cover of it
can retain `ac`; in particular, adjoining a single shape to the surviving family cannot work.
Hypotheses: none. The numeric names of `a,b,c` are `2,3,4`; their common parent is `1`.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definition 2.10,
Definition 2.13, and Lemma 4.2 (multifurcation clause). -/
theorem star_pick_requires_replacing_surviving_shape :
    let G : Finset (ℕ × ℕ) := {(0, 1), (1, 2), (1, 3), (1, 4)}
    let H := pick G (1, 2) (1, 3)
    IsNetwork 0 G ∧ IsNetwork 0 H ∧ ((1, 2), (1, 3)) ∈ picks G ∧
    (∃ P : CoverData ℕ, IsAcyclicCover 0 G P ∧ P.ordinary = {(1, {2, 3}), (1, {2, 4})} ∧
      P.middle = ∅ ∧ ∀ a ∈ profiles G P, ∀ b ∈ profiles G P, a.1 ∩ b.2 = ∅) ∧
    (∃ P : CoverData ℕ, IsAcyclicCover 0 H P ∧ P.ordinary = {(1, {3, 4})} ∧ P.middle = ∅) ∧
    ∀ P : CoverData ℕ, (1, {2, 4}) ∈ P.ordinary → ¬ IsCover 0 H P := by
  dsimp only
  refine ⟨⟨⟨id, by decide⟩, by decide⟩, ⟨⟨id, by decide⟩, by decide⟩, by decide, ?_, ?_, ?_⟩
  · refine ⟨starCover, ⟨?_, ⟨fun _ => 0, by decide⟩⟩, rfl, rfl, by decide⟩
    simp only [IsCover, starCover, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Finset.notMem_empty, not_false_eq_true, and_true, forall_eq_or_imp, Nat.reduceEqDiff,
      Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd, one_ne_zero,
      false_and, true_and, false_or, or_self, or_false, forall_eq, Nat.succ_ne_self, or_true,
      and_self, IsEmpty.forall_iff, implies_true, Finset.image_insert, Finset.image_singleton,
      ne_eq, exists_eq_or_imp, ↓existsAndEq, exists_const, forall_const, not_true_eq_false,
      imp_false, not_le, and_false]
    decide
  · refine ⟨repairedStarCover, ⟨?_, ⟨fun _ => 0, by decide⟩⟩, rfl, rfl⟩
    have hred : pick star (1, 2) (1, 3) = {(0, 1), (1, 3), (1, 4)} := by decide
    change IsCover 0 (pick star (1, 2) (1, 3)) repairedStarCover
    rw [hred]
    simp only [IsCover, repairedStarCover, Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq,
      Finset.notMem_empty, not_false_eq_true, and_true, forall_eq, Nat.reduceEqDiff,
      Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd, one_ne_zero, false_and,
      true_and, false_or, imp_self, implies_true, and_self, IsEmpty.forall_iff,
      Finset.image_insert, Finset.image_singleton, forall_eq_or_imp, ne_eq, exists_eq_left,
      exists_const, or_false, forall_const, not_true_eq_false, or_self, imp_false, not_le,
      Nat.succ_ne_self, or_true]
    decide
  · intro P hmember hvalid
    have h := (hvalid.1 _ hmember).2 2 (by decide) |>.1
    exact (by decide : (1, 2) ∉ pick star (1, 2) (1, 3)) h

private theorem mem_par {G : Finset (V × V)} {u v : V} : u ∈ parents G v ↔ (u, v) ∈ G := by
  constructor
  · rintro h
    obtain ⟨⟨a, b⟩, he, ha⟩ := Finset.mem_image.mp h
    obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
    change a = u at ha
    change b = v at he'
    simpa [ha, he'] using he
  · intro he
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩

private theorem mem_child {G : Finset (V × V)} {u v : V} : v ∈ children G u ↔ (u, v) ∈ G := by
  constructor
  · rintro h
    obtain ⟨⟨a, b⟩, he, hb⟩ := Finset.mem_image.mp h
    obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
    change b = v at hb
    change a = u at he'
    simpa [hb, he'] using he
  · intro he
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩

private theorem par_sub {G H : Finset (V × V)} (h : H ⊆ G) (v : V) :
    parents H v ⊆ parents G v := fun _ hu => mem_par.mpr (h (mem_par.mp hu))

private theorem par_diff (G H : Finset (V × V)) (v : V) :
    parents (G \ H) v = parents G v \ parents H v := by
  ext
  simp only [Finset.mem_sdiff, mem_par]

/-- A support tree is a choice of arcs of the network with no parent at the planted root,
exactly one parent at every original arc head, and at least one child at every original arc
tail. On a finite rooted DAG these conditions describe a spanning arborescence with precisely
the original leaves: parent chains terminate at the root, and no internal vertex becomes a leaf.
Tree-basedness means that such a support tree exists (suppressing its unary vertices gives a
base tree).
Hypotheses: `ρ` and `G` describe a phylogenetic network for the support-tree interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definition 2.14 and
Observation 2.15, pp. 10–11. -/
def TreeBased (ρ : V) (G : Finset (V × V)) : Prop :=
  ∃ T ⊆ G, (parents T ρ).card = 0 ∧ (∀ v ∈ G.image Prod.snd, (parents T v).card = 1) ∧
    ∀ u ∈ G.image Prod.fst, (children T u).Nonempty

private theorem out_one_of_retic {G : Finset (V × V)} {ρ r : V} (hN : IsNetwork ρ G)
    (hr : r ∈ G.image Prod.snd) (h : 2 ≤ (parents G r).card) : (children G r).card = 1 := by
  have hne : r ≠ ρ := by
    rintro rfl
    rw [hN.2.1] at h
    omega
  rcases hN.2.2.2 r (Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hr⟩) with t | b
  · have := t.1
    omega
  · exact b.2

private theorem support_of_cover {ρ : V} {G : Finset (V × V)} (hN : IsNetwork ρ G)
    {P : CoverData V} (hP : IsCover ρ G P) :
    let T := G \ P.middle
    (parents T ρ).card = 0 ∧ (∀ v ∈ G.image Prod.snd, (parents T v).card = 1) ∧
      ∀ u ∈ G.image Prod.fst, (children T u).Nonempty := by
  have hsub : P.middle ⊆ G := fun m hm => (hP.2.1 m hm).1
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.card_le_card (par_sub (Finset.sdiff_subset : G \ P.middle ⊆ G) ρ)
    simpa [hN.2.1] using this
  · intro v hv
    rw [par_diff, Finset.card_sdiff_of_subset (par_sub hsub v), hP.2.2.1 v hv]
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    have : 0 < (parents G e.2).card := Finset.card_pos.mpr ⟨e.1, mem_par.mpr he⟩
    omega
  · rintro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    by_cases hm : e ∈ P.middle
    · obtain ⟨_, _, hfree, hnot, _⟩ := hP.2.1 _ hm
      exact ⟨P.free e, mem_child.mpr (Finset.mem_sdiff.mpr ⟨hfree, hnot⟩)⟩
    · exact ⟨e.2, mem_child.mpr (Finset.mem_sdiff.mpr ⟨he, hm⟩)⟩

private def supportPairs (T : Finset (V × V)) : Finset (V × Finset V) :=
  ((T.image Prod.fst).product ((T.image Prod.snd).powersetCard 2)).filter
    fun a => a.2 ⊆ children T a.1

private def fromSupport (G T : Finset (V × V)) (F : V × V → V) : CoverData V :=
  ⟨supportPairs T, G \ T, F⟩

private theorem isCover_fromSupport {ρ : V} {G T : Finset (V × V)} (hN : IsNetwork ρ G)
    (ht : T ⊆ G) (hpar : ∀ v ∈ G.image Prod.snd, (parents T v).card = 1)
    (hout : ∀ u ∈ G.image Prod.fst, (children T u).Nonempty)
    {F : V × V → V} (hf : ∀ {m}, m ∈ G \ T → (m.1, F m) ∈ T) :
    IsCover ρ G (fromSupport G T F) := by
  classical
  let O := supportPairs T
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp (show a ∈ O from ha)
    refine ⟨(Finset.mem_powersetCard.mp (Finset.mem_product.mp hm).2).2, ?_⟩
    intro y hy
    have h := mem_child.mp (hs hy)
    exact ⟨ht h, fun h' => (Finset.mem_sdiff.mp h').2 h⟩
  · rintro ⟨t, r⟩ hm
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hm
    have hr := Finset.mem_image_of_mem Prod.snd he
    have hlt : parents T r < parents G r := lt_of_le_of_ne (par_sub ht r) (fun H =>
      hnot (mem_par.mp (H ▸ mem_par.mpr he : t ∈ parents T r)))
    have hret := Finset.card_lt_card hlt
    rw [hpar r hr] at hret
    have hf' := hf hm
    refine ⟨he, hret, ht hf', fun h => (Finset.mem_sdiff.mp h).2 hf', ?_⟩
    intro hbad
    have hedge := mem_child.mp hbad
    obtain ⟨z, hz⟩ := hout r (Finset.mem_image_of_mem Prod.fst hedge)
    have hz' := mem_child.mpr (ht (mem_child.mp hz))
    have hsame := Finset.card_le_one.mp (out_one_of_retic hN hr hret).le _ hz' _ hbad
    have hrz := mem_child.mp hz
    rw [hsame] at hrz
    have ht_eq_r := Finset.card_le_one.mp (hpar _ (Finset.mem_image_of_mem Prod.snd hedge)).le
      t (mem_par.mpr hf') r (mem_par.mpr hrz)
    obtain ⟨rank, hmono⟩ := hN.1
    exact (ne_of_lt (hmono _ he)) (congrArg rank ht_eq_r)
  · intro v hv
    change (parents (G \ T) v).card = _
    rw [par_diff, Finset.card_sdiff_of_subset (par_sub ht v), hpar v hv]
  · rintro ⟨t, y⟩ he _ hbranch hkeep
    have hty : (t, y) ∈ T := by
      by_contra h
      exact hkeep (Finset.mem_sdiff.mpr ⟨he, h⟩)
    by_cases hex : ∃ z ∈ children T t, z ≠ y
    · obtain ⟨z, hz, hne⟩ := hex
      left
      refine ⟨(t, {y, z}), ?_, rfl, by simp⟩
      change (t, {y, z}) ∈ O
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mk_mem_product (Finset.mem_image_of_mem Prod.fst hty)
        (Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair_eq_two_iff.mpr hne.symm⟩), ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_image_of_mem Prod.snd hty
        · exact Finset.mem_image_of_mem Prod.snd (mem_child.mp hz)
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_child.mpr hty
        · exact hz
    · have hall : ∀ z ∈ children T t, z = y := by
        intro z hz
        by_contra h
        exact hex ⟨z, hz, h⟩
      have hle : (children T t).card ≤ 1 := Finset.card_le_one.mpr
        (fun a ha b hb => (hall a ha).trans (hall b hb).symm)
      obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hle hbranch)
      have htw := mem_child.mp hw
      have hm : (t, w) ∈ G \ T := Finset.mem_sdiff.mpr ⟨htw, fun h => hnot (mem_child.mpr h)⟩
      exact Or.inr ⟨(t, w), hm, rfl, hall _ (mem_child.mpr (hf hm))⟩

private theorem cover_of_treeBased {ρ : V} {G : Finset (V × V)} (hN : IsNetwork ρ G)
    (hT : TreeBased ρ G) : ∃ P, IsCover ρ G P := by
  classical
  obtain ⟨T, ht, _, hpar, hout⟩ := hT
  let F (m : V × V) := if h : m.1 ∈ G.image Prod.fst then (hout _ h).choose else m.1
  refine ⟨fromSupport G T F, isCover_fromSupport hN ht hpar hout ?_⟩
  intro m hm
  have h := Finset.mem_image_of_mem Prod.fst (Finset.mem_sdiff.mp hm).1
  simpa only [F, dite_eq_left h] using mem_child.mp (hout _ h).choose_spec

/-- A finite phylogenetic network is tree-based exactly when its bulged network has a cherry
cover. Deleting the middle arcs recovers a support tree. Conversely, omitted arcs of a
support tree are the middle arcs; an outgoing support arc at their tail supplies a free edge.
Hypotheses: `G` is a finite simple planted phylogenetic network with root `ρ`; tree vertices
and reticulations may have arbitrary degrees permitted by `IsNetwork`.
Sources: van Iersel, Janssen, Jones, Murakami and Zeh, Adv. Appl. Math. 129 (2021), 102222,
doi:10.1016/j.aam.2021.102222, Theorem 3.3. -/
theorem treeBased_iff_exists_cherryCover {ρ : V} {G : Finset (V × V)} (hN : IsNetwork ρ G) :
    TreeBased ρ G ↔ ∃ P, IsCover ρ G P :=
  ⟨cover_of_treeBased hN, fun ⟨P, h⟩ => ⟨G \ P.middle, Finset.sdiff_subset, support_of_cover hN h⟩⟩

private theorem ordinary_profile {G : Finset (V × V)} {P : CoverData V} {a : V × Finset V}
    (ha : a ∈ P.ordinary) : (a.2, {a.1}) ∈ profiles G P :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

private theorem middle_profile {G : Finset (V × V)} {P : CoverData V} {m : V × V}
    (hm : m ∈ P.middle) : (insert (P.free m) (children G m.2), {m.1, m.2}) ∈ profiles G P :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)

private theorem internal_of_child {ρ t : V} {G : Finset (V × V)} {P : CoverData V}
    (hN : IsNetwork ρ G) (hP : IsCover ρ G P) (ht : t ≠ ρ) (htail : (children G t).Nonempty) :
    ∃ a ∈ profiles G P, t ∈ a.2 := by
  obtain ⟨w, hw⟩ := htail
  have htw := mem_child.mp hw
  by_cases hbranch : 2 ≤ (children G t).card
  · by_cases hm : (t, w) ∈ P.middle
    · exact ⟨_, middle_profile hm, by simp⟩
    · rcases hP.2.2.2 (t, w) htw ht hbranch hm with ⟨a, ha, ht', _⟩ | ⟨m, hm, ht', _⟩
      · exact ⟨_, ordinary_profile ha, by simp [ht']⟩
      · exact ⟨_, middle_profile hm, by simp [ht']⟩
  · have hpos := Finset.card_pos.mpr (show (children G t).Nonempty from ⟨w, hw⟩)
    have hdeg := hN.2.2.2 _ (Finset.mem_erase.mpr ⟨ht,
      Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst htw)⟩)
    have hi : 2 ≤ (parents G t).card := by rcases hdeg with h | h <;> omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (parents G t).card)
    have hq := hP.2.2.1 t (Finset.mem_image_of_mem Prod.snd (mem_par.mp hp))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (parents P.middle t).card)
    exact ⟨_, middle_profile (mem_par.mp hz), by simp⟩

private theorem head_ne_root {G : Finset (V × V)} {ρ t v : V} (hN : IsNetwork ρ G)
    (h : (t, v) ∈ G) : v ≠ ρ := by
  rintro rfl
  have hpos := Finset.card_pos.mpr (show (parents G v).Nonempty from ⟨t, mem_par.mpr h⟩)
  have := hN.2.1
  omega

private theorem legal_of_stems {G : Finset (V × V)} {u v x y : V}
    (hx : (u, x) ∈ G) (hy : (v, y) ∈ G) (hcx : (children G x).card = 0)
    (hcy : (children G y).card = 0) (hne : x ≠ y)
    (hp : u = v ∨ (2 ≤ (parents G u).card ∧ (v, u) ∈ G)) : ((u, x), (v, y)) ∈ picks G :=
  Finset.mem_filter.mpr ⟨Finset.mk_mem_product (Finset.mem_filter.mpr ⟨hx, hcx⟩)
    (Finset.mem_filter.mpr ⟨hy, hcy⟩), hne, hp⟩

/-- Every nonempty acyclic cherry cover gives a legal cherry-picking move. The endpoints of
any shape of minimum dependency rank have no children: an outgoing arc there would put that
vertex inside another shape, forcing a lower rank.
Hypotheses: `G` is a finite phylogenetic network rooted at `ρ` and `P` is an acyclic cherry
cover of its bulged network with at least one shape.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Lemma 4.2, first conclusion. -/
theorem picks_nonempty_of_acyclicCover {ρ : V} {G : Finset (V × V)} {P : CoverData V}
    (hN : IsNetwork ρ G) (hP : IsAcyclicCover ρ G P) (h : (profiles G P).Nonempty) :
    (picks G).Nonempty := by
  classical
  obtain ⟨hP, rank, hlt⟩ := hP
  obtain ⟨a, ha, hmin⟩ := (profiles G P).exists_min_image rank h
  have leaf {t x : V} (hx : x ∈ a.1) (htx : (t, x) ∈ G) : (children G x).card = 0 := by
    by_contra hnot
    obtain ⟨b, hb, hxb⟩ := internal_of_child hN hP (head_ne_root hN htx)
      (Finset.card_pos.mp (Nat.pos_of_ne_zero hnot))
    exact (not_lt_of_ge (hmin b hb)) (hlt a ha b hb ⟨x, Finset.mem_inter.mpr ⟨hx, hxb⟩⟩)
  rcases Finset.mem_union.mp ha with hc | hr
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hc, hv⟩ := hP.1 _ hs
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.2.card)
    have hx' := (hv x hx).1
    have hy' := (hv y hy).1
    exact ⟨_, legal_of_stems hx' hy' (leaf hx hx') (leaf hy hy') hne (.inl rfl)⟩
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hedge, hret, hf, _, hd⟩ := hP.2.1 _ hm
    have hcard := out_one_of_retic hN (Finset.mem_image_of_mem Prod.snd hedge) hret
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (children G m.2).card)
    have hne : x ≠ P.free m := fun he => hd (he ▸ hx)
    have hx' := mem_child.mp hx
    exact ⟨_, legal_of_stems hx' hf (leaf (Finset.mem_insert_of_mem hx) hx')
      (leaf (Finset.mem_insert_self _ _) hf) hne (.inr ⟨hret, hedge⟩)⟩

private def VertexOrder (G : Finset (V × V)) (P : CoverData V) (time : V → ℕ) : Prop :=
  ∀ a ∈ profiles G P, ∀ i ∈ a.2, ∀ x ∈ a.1, time x < time i

private theorem vertexOrder_of_acyclic {ρ : V} {G : Finset (V × V)} {P : CoverData V}
    (hp : IsAcyclicCover ρ G P) : ∃ time, VertexOrder G P time := by
  classical
  obtain ⟨_, rank, hr⟩ := hp
  let rows (v : V) := (profiles G P).filter fun a => v ∈ a.2
  let time (v : V) := (rows v).sup fun a => rank a + 1
  refine ⟨time, ?_⟩
  intro a ha i hi x hx
  have hu : time x ≤ rank a := Finset.sup_le fun b hb => by
    obtain ⟨hb', hxb⟩ := Finset.mem_filter.mp hb
    exact hr a ha b hb' ⟨x, Finset.mem_inter.mpr ⟨hx, hxb⟩⟩
  have hl : rank a + 1 ≤ time i := Finset.le_sup (f := fun a => rank a + 1)
    (Finset.mem_filter.mpr ⟨ha, hi⟩ : a ∈ rows i)
  omega

private theorem acyclic_of_vertexOrder {ρ : V} {G : Finset (V × V)} {P : CoverData V}
    (hp : IsCover ρ G P) {time : V → ℕ} (h : VertexOrder G P time) : IsAcyclicCover ρ G P := by
  let rank (a : Finset V × Finset V) := a.1.sup (fun x => time x + 1)
  refine ⟨hp, rank, ?_⟩
  rintro a _ b hb ⟨i, hi⟩
  have hi' := Finset.mem_inter.mp hi
  have hu : rank b ≤ time i := Finset.sup_le (fun x hx => h b hb i hi'.2 x hx)
  have hl : time i + 1 ≤ rank a := Finset.le_sup (f := fun x => time x + 1) hi'.1
  omega

private structure TimedSupport (ρ : V) (G T : Finset (V × V))
    (F : V × V → V) (time : V → ℕ) : Prop where
  sub : T ⊆ G
  parent : ∀ v ∈ G.image Prod.snd, (parents T v).card = 1
  child : ∀ u ∈ G.image Prod.fst, (children T u).Nonempty
  vertical : ∀ e ∈ T, e.1 ≠ ρ → time e.2 < time e.1
  side : ∀ m ∈ G \ T, (m.1, F m) ∈ T ∧ time (F m) < time m.2 ∧
    ∀ x ∈ children G m.2, time x < time m.1

private theorem acyclic_of_timed {ρ : V} {G T : Finset (V × V)} {F : V × V → V} {time : V → ℕ}
    (hN : IsNetwork ρ G) (s : TimedSupport ρ G T F time) :
    IsAcyclicCover ρ G (fromSupport G T F) := by
  have hc := isCover_fromSupport hN s.sub s.parent s.child (F := F) (fun h => (s.side _ h).1)
  apply acyclic_of_vertexOrder hc (time := time)
  intro a ha i hi x hx
  rcases Finset.mem_union.mp ha with ho | hm
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ho
    have hz' := Finset.mem_filter.mp (show z ∈ supportPairs T from hz)
    have ht := mem_child.mp (hz'.2 hx)
    obtain rfl := Finset.mem_singleton.mp hi
    apply s.vertical _ ht
    intro hr
    have hsize := (hc.1 _ hz).1
    have hle : z.2 ⊆ children G z.1 := fun w hw => mem_child.mpr ((hc.1 _ hz).2 w hw).1
    have hcard := Finset.card_le_card hle
    rw [hr, hN.2.2.1, hsize] at hcard
    omega
  · obtain ⟨m, hmid, rfl⟩ := Finset.mem_image.mp hm
    have hm' := Finset.mem_sdiff.mp (show m ∈ G \ T from hmid)
    obtain ⟨hfree, hlow, hupper⟩ := s.side _ hmid
    have hr := head_ne_root hN hm'.1
    have ht : m.1 ≠ ρ := by
      intro H
      have hne : m.2 ≠ F m := by
        intro heq
        apply hm'.2
        change (m.1, m.2) ∈ T
        rw [heq]
        exact hfree
      have hlt := Finset.one_lt_card.mpr
        ⟨m.2, mem_child.mpr hm'.1, F m, mem_child.mpr (s.sub hfree), hne⟩
      rw [H, hN.2.2.1] at hlt
      omega
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact s.vertical _ hfree ht
      · exact hupper _ hx
    · obtain rfl := Finset.mem_singleton.mp hi
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hlow
      · have ho := out_one_of_retic hN (Finset.mem_image_of_mem Prod.snd hm'.1) (hc.2.1 _ hmid).2.1
        obtain ⟨z, hz⟩ := s.child _ (Finset.mem_image_of_mem Prod.fst (mem_child.mp hx))
        have he := Finset.card_le_one.mp ho.le _ (mem_child.mpr (s.sub (mem_child.mp hz))) _ hx
        exact s.vertical _ (he ▸ mem_child.mp hz) hr

private theorem timed_of_acyclic {ρ : V} {G : Finset (V × V)} {P : CoverData V}
    (hN : IsNetwork ρ G) (hP : IsAcyclicCover ρ G P) :
    ∃ time, TimedSupport ρ G (G \ P.middle) P.free time := by
  obtain ⟨time, h⟩ := vertexOrder_of_acyclic hP
  have hc := hP.1
  have hs := support_of_cover hN hc
  refine ⟨time, Finset.sdiff_subset, hs.2.1, hs.2.2, ?_, ?_⟩
  · rintro ⟨t, y⟩ he hnr
    obtain ⟨hg, hm⟩ := Finset.mem_sdiff.mp he
    by_cases hbr : 2 ≤ (children G t).card
    · rcases hc.2.2.2 _ hg hnr hbr hm with ⟨a, ha, heq, hy⟩ | ⟨m, hm, ht, hy⟩
      · exact h _ (ordinary_profile ha) t (by simp [heq]) y hy
      · exact h _ (middle_profile hm) t (by simp [ht]) y (by simp [hy])
    · have hpos := Finset.card_pos.mpr (show (children G t).Nonempty from ⟨y, mem_child.mpr hg⟩)
      have hdeg := hN.2.2.2 t (Finset.mem_erase.mpr ⟨hnr,
        Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hg)⟩)
      have hi : 2 ≤ (parents G t).card := by rcases hdeg with h | h <;> omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (parents G t).card)
      have hq := hc.2.2.1 t (Finset.mem_image_of_mem Prod.snd (mem_par.mp hp))
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (parents P.middle t).card)
      exact h _ (middle_profile (mem_par.mp hz)) t (by simp) y
        (Finset.mem_insert_of_mem (mem_child.mpr hg))
  · intro m hm
    have hm' : m ∈ P.middle := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hm
      by_contra hh
      exact h₂ (Finset.mem_sdiff.mpr ⟨h₁, hh⟩)
    obtain ⟨_, _, hf, hnot, _⟩ := hc.2.1 m hm'
    have hp := middle_profile (G := G) hm'
    exact ⟨Finset.mem_sdiff.mpr ⟨hf, hnot⟩, h _ hp _ (by simp) _ (by simp),
      fun x hx => h _ hp _ (by simp) x (Finset.mem_insert_of_mem hx)⟩

private theorem par_erase (G : Finset (V × V)) (t x v : V) :
    parents (G.erase (t, x)) v = if v = x then (parents G v).erase t else parents G v := by
  ext w
  by_cases h : v = x <;> simp [mem_par, h, Finset.mem_erase, Prod.mk.injEq]

private theorem child_erase (G : Finset (V × V)) (t x v : V) :
    children (G.erase (t, x)) v = if v = t then (children G v).erase x else children G v := by
  ext w
  by_cases h : v = t <;> simp [mem_child, h, Finset.mem_erase, Prod.mk.injEq]

private theorem leaf_parent {ρ t x : V} {G : Finset (V × V)} (hN : IsNetwork ρ G)
    (hx : (t, x) ∈ G) (hl : (children G x).card = 0) : parents G x = {t} := by
  have hc := hN.2.2.2 _ (Finset.mem_erase.mpr ⟨head_ne_root hN hx,
    Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hx)⟩)
  have h1 : (parents G x).card = 1 := by rcases hc with h | h <;> omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hm := mem_par.mpr hx
  rw [hz, Finset.mem_singleton] at hm
  rwa [hm]

private theorem support_leaf_arc {ρ t x : V} {G T : Finset (V × V)} {F : V × V → V}
    {time : V → ℕ} (hN : IsNetwork ρ G) (s : TimedSupport ρ G T F time)
    (he : (t, x) ∈ G) (hl : (children G x).card = 0) : (t, x) ∈ T := by
  have hc := s.parent x (Finset.mem_image_of_mem Prod.snd he)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (parents T x).card)
  have hm := par_sub s.sub x hp
  rw [leaf_parent hN he hl, Finset.mem_singleton] at hm
  exact hm ▸ mem_par.mp hp

private theorem tail_ne_leaf {G : Finset (V × V)} {u v y : V} (he : (u, v) ∈ G)
    (hy : (children G y).card = 0) : u ≠ y := by
  rintro rfl
  have := Finset.card_pos.mpr (show (children G u).Nonempty from ⟨v, mem_child.mpr he⟩)
  omega

private theorem erase_leaf_head {ρ t x : V} {G : Finset (V × V)} (hN : IsNetwork ρ G)
    (hx : (t, x) ∈ G) (hl : (children G x).card = 0) : x ∉ (G.erase (t, x)).image Prod.snd := by
  rintro h
  obtain ⟨⟨p, w⟩, he, hw⟩ := Finset.mem_image.mp h
  change w = x at hw
  subst w
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp he
  have hm := mem_par.mpr hp
  rw [leaf_parent hN hx hl, Finset.mem_singleton] at hm
  exact hne (by rw [hm])

private theorem network_erase_multifurcation_leaf {ρ t x : V} {G : Finset (V × V)}
    (hN : IsNetwork ρ G) (hx : (t, x) ∈ G) (hl : (children G x).card = 0)
    (ht : 3 ≤ (children G t).card) : IsNetwork ρ (G.erase (t, x)) := by
  have hxr := head_ne_root hN hx
  have htr : t ≠ ρ := by rintro rfl; have := hN.2.2.1; omega
  have hpar := erase_leaf_head hN hx hl
  have hs : G.erase (t, x) ⊆ G := Finset.erase_subset _ _
  obtain ⟨rank, hrank⟩ := hN.1
  refine ⟨⟨rank, fun e he => hrank _ (hs he)⟩, ?_, ?_, ?_⟩
  · simpa only [par_erase, ite_eq_right hxr.symm] using hN.2.1
  · simpa only [child_erase, ite_eq_right htr.symm] using hN.2.2.1
  · intro v hv
    obtain ⟨hvr, hv⟩ := Finset.mem_erase.mp hv
    have hv' : v ∈ G.image Prod.fst ∪ G.image Prod.snd :=
      Finset.union_subset_union (Finset.image_mono Prod.fst hs) (Finset.image_mono Prod.snd hs) hv
    have hcase := hN.2.2.2 v (Finset.mem_erase.mpr ⟨hvr, hv'⟩)
    have hvx : v ≠ x := by
      rintro rfl
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
        exact tail_ne_leaf (hs he) hl heq
      · exact hpar h
    by_cases hvt : v = t
    · subst v
      have hp : (parents G t).card = 1 := by
        rcases hcase with h | h
        · exact h.1
        · have := h.2
          omega
      left
      constructor
      · simpa only [par_erase, ite_eq_right hvx] using hp
      · rw [child_erase, ite_eq_left rfl, Finset.card_erase_of_mem (mem_child.mpr hx)]
        omega
    · simpa only [par_erase, child_erase, ite_eq_right hvx, ite_eq_right hvt] using hcase

private theorem lower_leaf_time {ρ y : V} {G T : Finset (V × V)} {F : V × V → V}
    {time : V → ℕ} (hN : IsNetwork ρ G) (s : TimedSupport ρ G T F time)
    (hy : (children G y).card = 0) :
    TimedSupport ρ G T F (fun v => if v = y then 0 else time v) := by
  let L (v : V) := if v = y then 0 else time v
  have hle (v : V) : L v ≤ time v := by dsimp [L]; split <;> omega
  refine ⟨s.sub, s.parent, s.child, ?_, ?_⟩
  · intro e he hr
    rw [ite_eq_right (tail_ne_leaf (s.sub he) hy)]
    exact lt_of_le_of_lt (hle _) (s.vertical _ he hr)
  · intro m hm
    obtain ⟨hf, hret, hrest⟩ := s.side _ hm
    obtain ⟨hg, hnt⟩ := Finset.mem_sdiff.mp hm
    have hny : m.2 ≠ y := by
      intro hh
      exact hnt (support_leaf_arc hN s hg (hh ▸ hy))
    rw [ite_eq_right hny]
    exact ⟨hf, lt_of_le_of_lt (hle _) hret, fun x hx => by
      rw [ite_eq_right (tail_ne_leaf hg hy)]
      exact lt_of_le_of_lt (hle _) (hrest x hx)⟩

private theorem timed_erase_cherry {ρ t x y : V} {G T : Finset (V × V)} {F : V × V → V}
    {time : V → ℕ} (hN : IsNetwork ρ G) (s : TimedSupport ρ G T F time)
    (hx : (t, x) ∈ G) (hy : (t, y) ∈ G) (hlx : (children G x).card = 0)
    (hly : (children G y).card = 0) (hne : x ≠ y) (hzero : time y = 0) :
    TimedSupport ρ (G.erase (t, x)) (T.erase (t, x))
      (fun m => if m.1 = t then y else F m) time := by
  have hsub : G.erase (t, x) ⊆ G := Finset.erase_subset _ _
  have hty : (t, y) ∈ T.erase (t, x) :=
    Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd h).symm, support_leaf_arc hN s hy hly⟩
  refine ⟨fun e he => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1,
    s.sub (Finset.mem_erase.mp he).2⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvx : v ≠ x := fun h => erase_leaf_head hN hx hlx (h ▸ hv)
    rw [par_erase, ite_eq_right hvx]
    exact s.parent _ (Finset.image_mono Prod.snd hsub hv)
  · intro u hu
    by_cases h : u = t
    · subst u; exact ⟨y, mem_child.mpr hty⟩
    · rw [child_erase, ite_eq_right h]
      exact s.child _ (Finset.image_mono Prod.fst hsub hu)
  · intro e he hr
    exact s.vertical _ (Finset.mem_erase.mp he).2 hr
  · intro m hm
    obtain ⟨hgm, htm⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hne', hgm⟩ := Finset.mem_erase.mp hgm
    have hold := s.side m (Finset.mem_sdiff.mpr
      ⟨hgm, fun h => htm (Finset.mem_erase.mpr ⟨hne', h⟩)⟩)
    have hlow (z : V) (hz : z ∈ children (G.erase (t, x)) m.2) : time z < time m.1 :=
      hold.2.2 _ (mem_child.mpr (hsub (mem_child.mp hz)))
    by_cases h : m.1 = t
    · simp only [ite_eq_left h]
      exact ⟨h ▸ hty, hzero ▸ lt_of_le_of_lt (Nat.zero_le _) hold.2.1, hlow⟩
    · simp only [ite_eq_right h]
      exact ⟨Finset.mem_erase.mpr ⟨fun he => h (congrArg Prod.fst he), hold.1⟩, hold.2.1, hlow⟩

/-- Picking either orientation of an ordinary leaf cherry at a multifurcation preserves
existence of an acyclic cherry cover. The new family need not retain the other old shapes:
redirect free endpoints to the surviving leaf, and rebuild ordinary shapes from support arcs.
Hypotheses: `G` is a finite phylogenetic network rooted at `ρ` with acyclic cover `P`.
Hypotheses: `t` has at least three children, including distinct leaves `x` and `y`.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definitions 2.10 and 2.13;
existential cover update for the ordinary multifurcation case of Lemma 4.2 and Theorem 4.3. -/
theorem acyclicCover_pick_multifurcating_cherry {ρ t x y : V} {G : Finset (V × V)} {P : CoverData V}
    (hN : IsNetwork ρ G) (hP : IsAcyclicCover ρ G P) (ht : 3 ≤ (children G t).card)
    (hx : (t, x) ∈ G) (hy : (t, y) ∈ G) (hlx : (children G x).card = 0)
    (hly : (children G y).card = 0) (hne : x ≠ y) :
    ∃ Q, IsAcyclicCover ρ (pick G (t, x) (t, y)) Q := by
  obtain ⟨time, s⟩ := timed_of_acyclic hN hP
  have s' := lower_leaf_time hN s hly
  have small := timed_erase_cherry hN s' hx hy hlx hly hne (by simp)
  have hc := acyclic_of_timed (network_erase_multifurcation_leaf hN hx hlx ht) small
  have hdeg : (children (G.erase (t, x)) t).card ≠ 1 := by
    rw [child_erase, ite_eq_left rfl, Finset.card_erase_of_mem (mem_child.mpr hx)]
    omega
  have heq : pick G (t, x) (t, y) = G.erase (t, x) := by simp [pick, suppress, hdeg]
  rw [heq]
  exact ⟨_, hc⟩

/-- Deleting any set of middle arcs preserves the existence of an acyclic cover if the result
is already a phylogenetic network. The support tree and its vertex times survive unchanged;
ordinary shapes can be rebuilt from that same tree. Suppression is not assumed in this lemma.
Hypotheses: `G` is a finite rooted phylogenetic network with acyclic cover `P`.
Hypotheses: `H` contains every arc outside `P.middle`, is a subgraph of `G`, and is itself a
phylogenetic network with the same root `ρ`.
Sources: derived here from Definitions 2.10 and 2.13 of van Iersel et al. (2021),
doi:10.1016/j.aam.2021.102222. Section 2.2 describes deletion of a single middle arc. -/
theorem exists_acyclicCover_of_delete_middle {ρ : V} {G H : Finset (V × V)} {P : CoverData V}
    (hG : IsNetwork ρ G) (hP : IsAcyclicCover ρ G P) (hkeep : G \ P.middle ⊆ H)
    (hsub : H ⊆ G) (hH : IsNetwork ρ H) : ∃ Q, IsAcyclicCover ρ H Q := by
  obtain ⟨time, s⟩ := timed_of_acyclic hG hP
  have smaller : TimedSupport ρ H (G \ P.middle) P.free time := by
    refine ⟨hkeep, ?_, ?_, s.vertical, ?_⟩
    · intro v hv
      exact s.parent v (Finset.image_mono Prod.snd hsub hv)
    · intro u hu
      exact s.child u (Finset.image_mono Prod.fst hsub hu)
    · intro m hm
      obtain ⟨he, ht⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hf, htime, hbelow⟩ := s.side m (Finset.mem_sdiff.mpr ⟨hsub he, ht⟩)
      exact ⟨hf, htime, fun v hv => hbelow v (mem_child.mpr (hsub (mem_child.mp hv)))⟩
  exact ⟨_, acyclic_of_timed hH smaller⟩

end Phylogenetics.CherryCover
