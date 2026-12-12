/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.Blob
public import MathlibExt.Combinatorics.SimpleGraph.TreePathHull
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Suppressing degree-two vertices of a finite tree

Trace a path from one retained vertex to the next. If every omitted vertex has degree two,
there is exactly one continuation through each omitted vertex: thus the neighbours of a
retained vertex correspond to its original incident directions.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- For a graph `G` and a set `P` of retained vertices, two distinct vertices of `P` are
adjacent in the path trace if they are joined by a simple path in `G` with no internal vertex
in `P`.

Sources: Chernomor, von Haeseler and Minh (2016), Background (suppression in a tree);
graph formulation derived here, https://doi.org/10.1093/sysbio/syw037. -/
def pathTrace (G : SimpleGraph V) (P : Set V) : SimpleGraph P where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.IsPath ∧
    ∀ w ∈ p.support, w ≠ a.val → w ≠ b.val → w ∉ P
  symm := ⟨by
    intro a b h
    obtain ⟨hne, p, hp, hi⟩ := h
    exact ⟨hne.symm, p.reverse, hp.reverse, fun w hw ha hb => hi w (by simpa using hw) hb ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem compress {P : Set V} {a b : P} (p : G.Walk a.val b.val) (hp : p.IsPath) :
    ∃ w : (G.pathTrace P).Walk a b, ∀ t ∈ w.support, t.val ∈ p.support := by
  classical
  by_cases hab : a = b
  · subst b
    exact ⟨.nil, fun t ht => by simpa only [Walk.support_nil, List.mem_singleton.mp ht]
      using p.start_mem_support⟩
  by_cases hi : ∃ v ∈ p.support, v ≠ a.val ∧ v ≠ b.val ∧ v ∈ P
  · obtain ⟨v, hv, ha, hb, hP⟩ := hi
    let c : P := ⟨v, hP⟩
    obtain ⟨q, hq⟩ := compress (a := a) (b := c) (p.takeUntil v hv) (hp.takeUntil hv)
    obtain ⟨r, hr⟩ := compress (a := c) (b := b) (p.dropUntil v hv) (hp.dropUntil hv)
    refine ⟨q.append r, fun t ht => ?_⟩
    rcases (q.mem_support_append_iff r).mp ht with h | h
    · exact p.support_takeUntil_subset_support hv (hq _ h)
    · exact p.support_dropUntil_subset_support hv (hr _ h)
  · have hadj : (G.pathTrace P).Adj a b :=
      ⟨hab, p, hp, fun w hw ha hb hP => hi ⟨w, hw, ha, hb, hP⟩⟩
    refine ⟨hadj.toWalk, fun t ht => ?_⟩
    have ht : t = a ∨ t = b := by simpa [Adj.toWalk] using ht
    rcases ht with rfl | rfl
    · exact p.start_mem_support
    · exact p.end_mem_support
termination_by p.length
decreasing_by
  · classical exact p.length_takeUntil_lt_length hv hb
  · classical exact p.length_dropUntil_lt_length hv ha

/-- The path trace of a connected graph on a nonempty set of retained vertices is connected.

Sources: derived here by splitting a simple path at its internal retained vertices. -/
theorem Connected.pathTrace {P : Set V} (hc : G.Connected) (hne : P.Nonempty) :
    (G.pathTrace P).Connected := by
  let _ : Nonempty P := hne.to_subtype
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, hp⟩ := hc.exists_isPath a.val b.val
  exact (compress (a := a) (b := b) p hp).choose.reachable

/-- If `G` and its path trace on `P` are trees, a retained vertex between two others in the
trace lies between them in `G`, in the sense of additive path distances.

Sources: derived here by compressing the unique simple path of `G`. -/
theorem IsTree.dist_add_of_pathTrace {P : Set V} (hG : G.IsTree) (hK : (G.pathTrace P).IsTree)
    (a b c : P) (h : (G.pathTrace P).dist a b + (G.pathTrace P).dist b c =
      (G.pathTrace P).dist a c) : G.dist a.val b.val + G.dist b.val c.val = G.dist a.val c.val := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a.val c.val
  obtain ⟨w, hw⟩ := compress (a := a) (b := c) p hp
  have hm := (hK.mem_support_iff_dist_add w.toPath.val w.toPath.property).mpr h
  exact (hG.mem_support_iff_dist_add p hp).mp (hw b (w.support_toPath_subset_support hm))

private theorem other_unique [Fintype V] [DecidableRel G.Adj] {x a b c : V}
    (hd : G.degree x = 2) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  classical
  let N := (G.neighborFinset x).erase a
  have hN : N.card ≤ 1 := by
    change ((G.neighborFinset x).erase a).card ≤ 1
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ha),
      card_neighborFinset_eq_degree, hd]
  exact Finset.card_le_one.mp hN _ (Finset.mem_erase.mpr ⟨hba, (G.mem_neighborFinset _ _).mpr hb⟩)
    _ (Finset.mem_erase.mpr ⟨hca, (G.mem_neighborFinset _ _).mpr hc⟩)

-- Two paths through degree-two vertices that arrive from the same previous vertex cannot
-- diverge before reaching their first retained vertex.
private theorem endpoint_eq [Fintype V] [DecidableRel G.Adj] {P : Set V}
    (hd : ∀ v ∉ P, G.degree v = 2) {u y : V} (p : G.Walk u y) (hp : p.IsPath)
    (hy : y ∈ P) (hpi : ∀ w ∈ p.support, w ≠ y → w ∉ P) {z t : V} (q : G.Walk u z)
    (hq : q.IsPath) (hz : z ∈ P) (hqi : ∀ w ∈ q.support, w ≠ z → w ∉ P)
    (htu : G.Adj t u) (htp : t ∉ p.support) (htq : t ∉ q.support) : y = z := by
  induction p generalizing z t with
  | nil => exact by_contra fun hn => hqi _ q.start_mem_support hn hy
  | @cons u v y huv p ih =>
    obtain ⟨hpp, hun⟩ := (Walk.cons_isPath_iff huv p).mp hp
    have huy : u ≠ y := fun he => hun (he ▸ p.end_mem_support)
    have hu := hpi u (Walk.start_mem_support _) huy
    cases q with
    | nil => exact (hu hz).elim
    | @cons _ v' z huv' q =>
      obtain ⟨hqq, hun'⟩ := (Walk.cons_isPath_iff huv' q).mp hq
      have hvt : v ≠ t := fun he => htp (he ▸ List.mem_cons_of_mem _ p.start_mem_support)
      have hvt' : v' ≠ t := fun he => htq (he ▸ List.mem_cons_of_mem _ q.start_mem_support)
      obtain rfl := other_unique (hd u hu) htu.symm huv huv' hvt hvt'
      exact ih hpp hy (fun w hw => hpi w (List.mem_cons_of_mem _ hw)) q hqq hz
        (fun w hw => hqi w (List.mem_cons_of_mem _ hw)) huv hun hun'

private theorem extend [Fintype V] [DecidableRel G.Adj] {P : Set V} (hG : G.IsTree)
    (hd : ∀ v ∉ P, G.degree v = 2) {x n y : V} (hxn : G.Adj x n) (p : G.Walk x y)
    (hp : p.IsPath) (hn : n ∈ p.support) (hi : ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∉ P) :
    ∃ z ∈ P, x ≠ z ∧ ∃ q : G.Walk x z, q.IsPath ∧ n ∈ q.support ∧
      ∀ w ∈ q.support, w ≠ x → w ≠ z → w ∉ P := by
  classical
  have hnil : ¬p.Nil := by
    intro hn'
    have h := Walk.nil_iff_support_eq.mp hn'
    rw [h, List.mem_singleton] at hn
    exact hxn.ne hn.symm
  by_cases hy : y ∈ P
  · exact ⟨y, hy, fun ex => hnil (hp.nil_iff_eq.mpr ex), p, hp, hn, hi⟩
  have hdeg := hd y hy
  have hprev : G.Adj y p.penultimate := (Walk.adj_penultimate hnil).symm
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (G.neighborFinset y).card by
    rw [card_neighborFinset_eq_degree, hdeg]; decide)
  obtain ⟨z, hyz, hne⟩ : ∃ z, G.Adj y z ∧ z ≠ p.penultimate := by
    by_cases he : a = p.penultimate
    · exact ⟨b, (G.mem_neighborFinset _ _).mp hb, he ▸ hab.symm⟩
    · exact ⟨a, (G.mem_neighborFinset _ _).mp ha, he⟩
  have hz : z ∉ p.support := fun hm => hne (hG.isAcyclic.eq_penultimate_of_adj_end hp hyz hm)
  have hp' := hp.concat hz hyz
  apply extend hG hd hxn (p.concat hyz) hp' (p.support_subset_support_concat hyz hn)
  intro w hw hxt hzt
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | hw
  · by_cases he : w = y
    · exact he ▸ hy
    · exact hi _ hw hxt he
  · exact (hzt hw).elim
termination_by Fintype.card V - p.length
decreasing_by
  have hh := hp'.length_lt
  rw [Walk.length_concat] at hh ⊢
  omega

private theorem end_eq_of_snd_eq [Fintype V] [DecidableRel G.Adj] {P : Set V}
    (hd : ∀ v ∉ P, G.degree v = 2) {x y z : V} (p : G.Walk x y) (q : G.Walk x z)
    (hp : p.IsPath) (hq : q.IsPath) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y ∈ P) (hz : z ∈ P)
    (hpi : ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∉ P)
    (hqi : ∀ w ∈ q.support, w ≠ x → w ≠ z → w ∉ P) (hn : p.snd = q.snd) : y = z := by
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons x v y hxv p =>
    cases q with
    | nil => exact (hxz rfl).elim
    | @cons _ v' z _ q =>
      simp only [Walk.snd_cons] at hn
      subst v'
      obtain ⟨hp, hxp⟩ := (Walk.cons_isPath_iff ..).mp hp
      obtain ⟨hq, hxq⟩ := (Walk.cons_isPath_iff ..).mp hq
      apply endpoint_eq hd p hp hy _ q hq hz _ hxv hxp hxq
      · exact fun w hw => hpi w (List.mem_cons_of_mem _ hw) (fun e => hxp (e ▸ hw))
      · exact fun w hw => hqi w (List.mem_cons_of_mem _ hw) (fun e => hxq (e ▸ hw))

attribute [local instance low] Classical.propDecidable

/-- In a finite tree, suppose every vertex outside `P` has degree two. Then every retained
vertex has the same degree in the path trace on `P` as in the original tree.

Sources: derived here by following each incident edge until the next retained vertex. -/
theorem IsTree.degree_pathTrace [Fintype V] [DecidableRel G.Adj] (hG : G.IsTree) (P : Set V)
    (hd : ∀ v ∉ P, G.degree v = 2) (x : P) :
    (G.pathTrace P).degree x = G.degree x.val := by
  classical
  let K := G.pathTrace P
  have spec (y : K.neighborSet x) := (show (G.pathTrace P).Adj x y.val from y.property).2
  let w (y : K.neighborSet x) : G.Walk x.val y.val.val := (spec y).choose
  have ne (y : K.neighborSet x) : x.val ≠ y.val.val :=
    fun e => (show (G.pathTrace P).Adj x y.val from y.property).1 (Subtype.ext e)
  let f (y : K.neighborSet x) : G.neighborSet x.val :=
    ⟨(w y).snd, Walk.adj_snd (Walk.not_nil_of_ne (ne y))⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine @Fintype.card_congr _ _ _ _ (Equiv.ofBijective f ?_)
  constructor
  · intro y z he
    exact Subtype.ext (Subtype.ext (end_eq_of_snd_eq hd (w y) (w z) (spec y).choose_spec.1
      (spec z).choose_spec.1 (ne y) (ne z) y.val.property z.val.property
      (spec y).choose_spec.2 (spec z).choose_spec.2 (congrArg Subtype.val he)))
  · rintro ⟨n, hn⟩
    have hxn : G.Adj x.val n := hn
    obtain ⟨z, hz, hxz, q, hq, hnq, hqi⟩ := extend hG hd hxn hxn.toWalk hxn.isPath_toWalk
      hxn.toWalk.end_mem_support (by simp [Adj.toWalk])
    let y : K.neighborSet x := ⟨⟨z, hz⟩, fun e => hxz (congrArg Subtype.val e), q, hq, hqi⟩
    have eq : w y = q := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path x.val z).elim ⟨w y, (spec y).choose_spec.1⟩ ⟨q, hq⟩)
    refine ⟨y, Subtype.ext ?_⟩
    change (w y).snd = n
    rw [eq]
    exact (hG.isAcyclic.eq_snd_of_adj_start hq hxn hnq).symm

/-- Suppressing vertices of degree two in a finite tree gives a tree: `P` must be nonempty
and contain every vertex whose degree is not two. Its edges are precisely the paths between
distinct retained vertices having no internal retained vertex.

Sources: Chernomor, von Haeseler and Minh (2016), Background (degree-two suppression),
https://doi.org/10.1093/sysbio/syw037; the graph theorem is derived here. -/
theorem IsTree.pathTrace [Fintype V] [DecidableRel G.Adj] (hG : G.IsTree) (P : Set V)
    (hne : P.Nonempty) (hd : ∀ v ∉ P, G.degree v = 2) : (G.pathTrace P).IsTree := by
  classical
  let K := G.pathTrace P
  have hK := hG.connected.pathTrace hne
  have hsum := Fintype.sum_subtype_add_sum_subtype (· ∈ P) (fun v => G.degree v)
  have hkeep : (∑ v : P, G.degree v.val) = ∑ v : P, K.degree v :=
    Finset.sum_congr rfl fun v _ => (hG.degree_pathTrace P hd v).symm
  have hrem : (∑ v : {a // a ∉ P}, G.degree v.val) = Fintype.card {a // a ∉ P} * 2 := by
    simp [fun v : {a // a ∉ P} => hd v.val v.property]
  rw [hkeep, hrem, K.sum_degrees_eq_twice_card_edges, G.sum_degrees_eq_twice_card_edges,
    Fintype.card_subtype_compl] at hsum
  have hle : Fintype.card P ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
  have hcard := hG.card_edgeFinset
  refine isTree_iff_connected_and_card.mpr ⟨hK, ?_⟩
  change Nat.card K.edgeSet + 1 = Nat.card P
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_eq_nat_card] at hsum hcard hle ⊢
  change 2 * K.edgeFinset.card + (Nat.card V - Nat.card P) * 2 = 2 * G.edgeFinset.card at hsum
  change G.edgeFinset.card + 1 = Nat.card V at hcard
  omega

/-- If `G` and its trace on `P` are trees, an oriented trace edge `p → q` starts along an
original edge `p → n` inducing the same orientation on every retained vertex: it is closer to
`q` than to `p` in the trace exactly when it is closer to `n` than to `p` in `G`.

Sources: Chernomor, von Haeseler and Minh (2016), equation (2),
https://doi.org/10.1093/sysbio/syw037; the graph-theoretic restriction is derived here. -/
theorem IsTree.exists_adj_same_side_pathTrace {P : Set V} (hG : G.IsTree)
    (hK : (G.pathTrace P).IsTree) {p q : P} (hpq : (G.pathTrace P).Adj p q) :
    ∃ n, G.Adj p.val n ∧ ∀ t : P, (G.pathTrace P).dist t q < (G.pathTrace P).dist t p ↔
      G.dist t.val n < G.dist t.val p.val := by
  have hne := hpq.1
  obtain ⟨w, hw, -⟩ := hpq.2
  have hpn := Walk.adj_snd (p := w) (Walk.not_nil_of_ne (fun e => hne (Subtype.ext e)))
  have hs := (hG.mem_support_iff_dist_add w hw).mp (w.getVert_mem_support 1)
  change G.dist p.val w.snd + G.dist w.snd q.val = G.dist p.val q.val at hs
  rw [dist_eq_one_iff_adj.mpr hpn] at hs
  have ed : (G.pathTrace P).dist p q = 1 := dist_eq_one_iff_adj.mpr hpq
  have de : (G.pathTrace P).dist q p = 1 := dist_eq_one_iff_adj.mpr hpq.symm
  refine ⟨w.snd, hpn, fun t => ?_⟩
  rcases hK.dist_eq_dist_add_one_of_adj t hpq with h | h
  · have h₁ := hG.dist_add_of_pathTrace hK t q p (by rw [de, h])
    have h₂ := hG.connected.dist_triangle (u := t.val) (v := q.val) (w := w.snd)
    rw [dist_comm (u := q.val) (v := p.val)] at h₁
    rw [dist_comm (u := q.val) (v := w.snd)] at h₂
    omega
  · have h₁ := hG.dist_add_of_pathTrace hK t p q (by rw [ed, h])
    have h₂ := hG.connected.dist_triangle (u := t.val) (v := w.snd) (w := q.val)
    omega

/-- For any graph, `suppressDegreeTwo` is the path trace on the vertices whose neighbor sets
have natural cardinality different from two. On a finite graph this is precisely the condition
that the ordinary degree is not two.

Sources: derived here from `SimpleGraph.suppressDegreeTwo` and `SimpleGraph.pathTrace`. -/
theorem suppressDegreeTwo_eq_pathTrace (G : SimpleGraph V) :
    G.suppressDegreeTwo = G.pathTrace {v | (G.neighborSet v).ncard ≠ 2} := by
  classical
  ext u v
  simp only [suppressDegreeTwo, pathTrace, Set.mem_ofPred_eq, not_not]

/-- Suppression of all degree-two vertices of a finite tree produces a tree, including when
the original tree consists of just one vertex.

Sources: derived here from `SimpleGraph.IsTree.pathTrace` and the leaf theorem for finite trees. -/
theorem IsTree.suppressDegreeTwo [Finite V] (hG : G.IsTree) : G.suppressDegreeTwo.IsTree := by
  classical
  let _ := Fintype.ofFinite V
  rw [suppressDegreeTwo_eq_pathTrace]
  apply hG.pathTrace
  · rcases subsingleton_or_nontrivial V with hs | hn
    · obtain ⟨v⟩ := hG.connected.nonempty
      exact ⟨v, by simp⟩
    · obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      exact ⟨v, by simp [G.ncard_neighborSet, hv]⟩
  · intro v hv
    exact (G.ncard_neighborSet v).symm.trans (not_not.mp hv)

/-- In a finite tree, the natural cardinality of the neighbor set of each retained vertex
of `suppressDegreeTwo` equals its degree in the original tree, also expressed as the natural
cardinality of its neighbor set.

Sources: derived here from `SimpleGraph.IsTree.degree_pathTrace`. -/
theorem IsTree.ncard_neighborSet_suppressDegreeTwo [Finite V] (hG : G.IsTree)
    (x : {v : V // (G.neighborSet v).ncard ≠ 2}) :
    (G.suppressDegreeTwo.neighborSet x).ncard = (G.neighborSet x.val).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let P : Set V := {v | (G.neighborSet v).ncard ≠ 2}
  have omitted (v : V) (hv : v ∉ P) : G.degree v = 2 :=
    (G.ncard_neighborSet v).symm.trans (not_not.mp hv)
  have he := hG.degree_pathTrace P omitted x
  rw [suppressDegreeTwo_eq_pathTrace, ncard_neighborSet, ncard_neighborSet]
  let degree (d : Fintype ((G.pathTrace P).neighborSet x)) :=
    @SimpleGraph.degree _ (G.pathTrace P) x d
  exact (congrArg degree (Subsingleton.elim _ _)).trans he

end SimpleGraph
