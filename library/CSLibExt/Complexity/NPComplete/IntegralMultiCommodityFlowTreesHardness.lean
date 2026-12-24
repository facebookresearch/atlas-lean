/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn

/-!
# SAT reduces to integral multicommodity flow on trees

Use the well-formed instances of multiple choice matching produced by the SAT reduction.
For each listed edge, put two private leaves below the branch for its class. They can send
one unit to each other, or two units in total to the leaves for the two endpoints. Only the
second option improves on one unit. The unit capacities at the endpoints and capacity two
on each class branch make the improving edges a matching with distinct classes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MultipleChoiceMatching (MultipleChoiceMatchingInstance MultipleChoiceMatchingFeasible)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Input := MultipleChoiceMatchingInstance
private abbrev Idx (x : Input) := Fin x.2.1.length

private def row (x : Input) (i : Idx x) : Triple := x.2.1.get i

private def touches (x : Input) (i : Idx x) (v : ℕ) : Prop :=
  v = (row x i).1 ∨ v = (row x i).2.1

private def Compatible (x : Input) (s : Finset (Idx x)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (row x i).2.2 = (row x j).2.2 ∨
    (∃ v, touches x i v ∧ touches x j v) → i = j

variable {x : Input}

private theorem listed (x : Input) (i : Idx x) :
    ((row x i).1, (row x i).2.1) ∈ MultipleChoiceMatching.edgeList x :=
  List.mem_map_of_mem (List.get_mem _ _)

/-- Pass between matching subgraphs and compatible sets of row indices. -/
private theorem matching_iff (hw : MultipleChoiceMatching.WellFormed x) :
    MultipleChoiceMatchingFeasible x ↔ ∃ s : Finset (Idx x), x.2.2 ≤ s.card ∧ Compatible x s := by
  classical
  let G := MultipleChoiceMatching.Graph x
  have bounds (i : Idx x) := hw.2.1 _ (listed x i)
  let u (i : Idx x) : Fin x.1 := ⟨(row x i).1, (bounds i).1⟩
  let v (i : Idx x) : Fin x.1 := ⟨(row x i).2.1, (bounds i).2.1⟩
  let key (i : Idx x) := s(u i, v i)
  have adj (i : Idx x) : G.Adj (u i) (v i) :=
    ⟨fun h => (bounds i).2.2.1 (congrArg Fin.val h), Or.inl (listed x i)⟩
  have nd : x.2.1.Nodup := List.Nodup.of_map _ hw.1
  have inj : Function.Injective key := by
    intro i j h
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · apply nd.get_inj_iff.mp
      apply List.inj_on_of_nodup_map hw.1 (List.get_mem _ _) (List.get_mem _ _)
      exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have he : ((u i).val, (v i).val) ∈ MultipleChoiceMatching.edgeList x := listed x i
      rw [ha, hb] at he
      exact ((bounds j).2.2.2 he).elim
  constructor
  · rintro ⟨M, hm, hk, hc⟩
    let s := Finset.univ.filter fun i => key i ∈ M.edgeSet
    have hs (i) : i ∈ s ↔ M.Adj (u i) (v i) := by simp [s, key]
    refine ⟨s, hk.trans ?_, ?_⟩
    · rw [← Finset.card_image_of_injective s inj, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_
      rintro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab := M.adj_sub (M.mem_edgeSet.mp he)
        suffices ∃ i, key i = s(a, b) by
          obtain ⟨i, hi⟩ := this
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ he⟩, hi⟩
        rcases hab.2 with h | h <;>
          obtain ⟨e, he', heq⟩ := List.mem_map.mp h <;>
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he' <;>
          obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        · exact ⟨i, Sym2.eq_iff.mpr (.inl ⟨Fin.ext ha, Fin.ext hb⟩)⟩
        · exact ⟨i, Sym2.eq_iff.mpr (.inr ⟨Fin.ext ha, Fin.ext hb⟩)⟩
    · intro i hi j hj h
      have ai := (hs i).mp hi
      have aj := (hs j).mp hj
      rcases h with h | ⟨w, hw₁, hw₂⟩
      · exact nd.get_inj_iff.mp (hc _ (List.get_mem _ i) _ (List.get_mem _ j) h
          ⟨_, _, ai⟩ ⟨_, _, aj⟩)
      apply inj
      unfold key
      apply Sym2.eq_iff.mpr
      change w = (u i).val ∨ w = (v i).val at hw₁
      change w = (u j).val ∨ w = (v j).val at hw₂
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · have he : u i = u j := Fin.ext (h.symm.trans h')
        exact .inl ⟨he, hm.eq_of_adj_left ai (he.symm ▸ aj)⟩
      · have he : u i = v j := Fin.ext (h.symm.trans h')
        exact .inr ⟨he, hm.eq_of_adj_left ai (he.symm ▸ aj.symm)⟩
      · have he : v i = u j := Fin.ext (h.symm.trans h')
        exact .inr ⟨hm.eq_of_adj_left ai.symm (he.symm ▸ aj), he⟩
      · have he : v i = v j := Fin.ext (h.symm.trans h')
        exact .inl ⟨hm.eq_of_adj_left ai.symm (he.symm ▸ aj.symm), he⟩
  · rintro ⟨s, hk, hc⟩
    let M := ⨆ i : s, G.subgraphOfAdj (adj i)
    have edgesM : M.edgeSet = ↑(s.image key) := by
      ext e
      simp only [M, SimpleGraph.Subgraph.edgeSet_iSup, SimpleGraph.edgeSet_subgraphOfAdj,
        Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image, Subtype.exists]
      simp [key, eq_comm]
    refine ⟨M, SimpleGraph.Subgraph.IsMatching.iSup (fun i => .subgraphOfAdj (adj i)) ?_,
      by rwa [edgesM, Set.ncard_coe_finset, Finset.card_image_of_injective _ inj], ?_⟩
    · intro i j hne
      rw [SimpleGraph.support_subgraphOfAdj, SimpleGraph.support_subgraphOfAdj]
      refine Set.disjoint_left.mpr fun w hi hj => hne (Subtype.ext (hc i i.property j j.property
        (.inr ⟨w.val, ?_, ?_⟩)))
      · simpa [touches, u, v, Fin.ext_iff] using hi
      · simpa [touches, u, v, Fin.ext_iff] using hj
    · have mem (i : Idx x) (h : M.Adj (u i) (v i)) : i ∈ s := by
        have hm : key i ∈ M.edgeSet := M.mem_edgeSet.mpr h
        rw [edgesM, Finset.mem_coe, Finset.mem_image] at hm
        obtain ⟨j, hj, he⟩ := hm
        exact inj he ▸ hj
      rintro e he e' he' h ⟨_, _, ha⟩ ⟨_, _, hb⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he'
      exact congrArg x.2.1.get (hc i (mem i ha) j (mem j hb) (.inl h))

/-! ### The tree and the requests -/

/-- Count smaller labels, retaining multiplicities. This is injective on the labels present
and keeps the tree small even for exponentially large vertex numbers or class labels. -/
private def rank (l : List ℕ) (a : ℕ) := l.countP fun b => decide (b < a)

private theorem rank_lt {a : ℕ} {l : List ℕ} (ha : a ∈ l) : rank l a < l.length :=
  List.countP_lt_length_iff.mpr ⟨a, ha, by simp⟩

private theorem rank_strict {a b : ℕ} {l : List ℕ} (ha : a ∈ l) (h : a < b) :
    rank l a < rank l b := by
  unfold rank
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    rcases List.mem_cons.mp ha with rfl | ha
    · have := List.countP_mono_left (l := l) (p := fun d => decide (d < a))
        (q := fun d => decide (d < b)) fun d _ hd => by simpa using (of_decide_eq_true hd).trans h
      simp [h, this]
    · specialize ih ha
      split_ifs <;> omega

private theorem rank_inj {a b : ℕ} {l : List ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (he : rank l a = rank l b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact ((rank_strict ha h).ne he).elim
  · exact h
  · exact ((rank_strict hb h).ne he.symm).elim

private def vertices (x : Input) := x.2.1.map Prod.fst ++ x.2.1.map fun e => e.2.1
private def classes (x : Input) := x.2.1.map fun e => e.2.2

private theorem vertices_length (x : Input) : (vertices x).length = 2 * x.2.1.length := by
  simp [vertices, two_mul]

private theorem vertex_mem {i : Idx x} {v : ℕ} (h : touches x i v) : v ∈ vertices x := by
  rcases h with rfl | rfl
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ _))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _))

private theorem class_mem (i : Idx x) : (row x i).2.2 ∈ classes x :=
  List.mem_map_of_mem (List.get_mem _ _)

private def aLeaf (i : Idx x) := i.val
private def bLeaf (i : Idx x) := x.2.1.length + i.val
private def vertex (x : Input) (v : ℕ) := 2 * x.2.1.length + rank (vertices x) v
private def branch (i : Idx x) := 4 * x.2.1.length + rank (classes x) (row x i).2.2
private def root (x : Input) := 5 * x.2.1.length

private theorem vertex_bounds {v : ℕ} (h : v ∈ vertices x) :
    2 * x.2.1.length ≤ vertex x v ∧ vertex x v < 4 * x.2.1.length := by
  have := rank_lt h
  rw [vertices_length] at this
  unfold vertex
  omega

private theorem branch_bounds (i : Idx x) :
    4 * x.2.1.length ≤ branch i ∧ branch i < root x := by
  have h := rank_lt (class_mem i)
  rw [classes, List.length_map] at h
  unfold branch root
  unfold classes
  omega

private def links (x : Input) : List Triple :=
  List.ofFn (fun i : Idx x => (aLeaf i, branch i, 1)) ++
  List.ofFn (fun i : Idx x => (bLeaf i, branch i, 1)) ++
  (List.range (vertices x).length).map (fun j => (2 * x.2.1.length + j, root x, 1)) ++
  (List.range x.2.1.length).map (fun j => (4 * x.2.1.length + j, root x, 2))

private def requests (x : Input) :=
  Fin.append (Fin.append (fun i : Idx x => (aLeaf i, bLeaf i))
    (fun i => (aLeaf i, vertex x (row x i).1)))
    (fun i => (bLeaf i, vertex x (row x i).2.1))

private def target (x : Input) : IntegralMultiCommodityFlowTreesInstance :=
  (root x + 1, links x, List.ofFn (requests x), x.2.1.length + x.2.2)

private theorem mem_links {e : Triple} : e ∈ links x ↔
    (∃ i : Idx x, (aLeaf i, branch i, 1) = e) ∨ (∃ i : Idx x, (bLeaf i, branch i, 1) = e) ∨
    (∃ v, 2 * x.2.1.length ≤ v ∧ v < 4 * x.2.1.length ∧ (v, root x, 1) = e) ∨
    (∃ c, 4 * x.2.1.length ≤ c ∧ c < root x ∧ (c, root x, 2) = e) := by
  simp only [links, List.mem_append, List.mem_ofFn, List.mem_map, List.mem_range, vertices_length,
    or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨v, h, h', rfl⟩
      exact ⟨v - 2 * x.2.1.length, by omega, by rw [Nat.add_sub_of_le h]⟩
  · unfold root
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨v, h, h', rfl⟩
      exact ⟨v - 4 * x.2.1.length, by omega, by rw [Nat.add_sub_of_le h]⟩

private theorem children (x : Input) : (links x).map Prod.fst = List.range (root x) := by
  have hr (m : ℕ) : List.ofFn (@Fin.val m) = List.range m := by
    apply List.ext_getElem <;> simp
  simp only [links, List.map_append, List.map_ofFn, List.map_map, Function.comp_def,
    aLeaf, bLeaf, vertices_length]
  rw [hr, show List.ofFn (fun i : Idx x => x.2.1.length + i.val) =
    (List.range x.2.1.length).map (x.2.1.length + ·) by rw [← hr, List.map_ofFn]; rfl]
  rw [← List.range_add, ← two_mul, ← List.range_add,
    show 2 * x.2.1.length + 2 * x.2.1.length = 4 * x.2.1.length by omega, ← List.range_add]
  congr 1
  unfold root
  omega

private theorem link_bounds {e : Triple} (he : e ∈ links x) : e.1 < e.2.1 ∧ e.2.1 ≤ root x := by
  rcases mem_links.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨v, _, hv, rfl⟩ | ⟨c, _, hc, rfl⟩
  · have := branch_bounds i
    simp only [aLeaf]
    omega
  · have := branch_bounds i
    simp only [bLeaf]
    omega
  · simp only [root]
    omega
  · exact ⟨hc, le_rfl⟩

private theorem edge_bounds {p : ℕ × ℕ} (hp : p ∈ edges (target x)) :
    p.1 < p.2 ∧ p.2 ≤ root x := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact link_bounds he

private theorem reach_root (v : Fin (root x + 1)) :
    (Graph (target x)).Reachable v ⟨root x, Nat.lt_succ_self _⟩ := by
  by_cases h : v.val = root x
  · exact (Fin.ext h : v = ⟨root x, by omega⟩) ▸ SimpleGraph.Reachable.rfl
  have hv : v.val ∈ (links x).map Prod.fst := by rw [children, List.mem_range]; omega
  obtain ⟨e, he, hv⟩ := List.mem_map.mp hv
  obtain ⟨ha, hb⟩ := link_bounds he
  let w : Fin (root x + 1) := ⟨e.2.1, by omega⟩
  have hadj : (Graph (target x)).Adj v w := by
    refine ⟨fun heq => ?_, Or.inl ?_⟩
    · have := congrArg Fin.val heq
      dsimp [w] at this
      omega
    · exact List.mem_map.mpr ⟨e, he, Prod.ext hv rfl⟩
  exact hadj.reachable.trans (reach_root w)
termination_by root x - v.val
decreasing_by omega

private theorem tree (x : Input) : (Graph (target x)).IsTree := by
  classical
  let _ : Nonempty (Fin (target x).1) := ⟨⟨root x, Nat.lt_succ_self _⟩⟩
  have conn : (Graph (target x)).Connected :=
    ⟨fun a b => (reach_root a).trans (reach_root b).symm⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn,
    le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let keys := (links x).map fun e => s(e.1, e.2.1)
  have sub : Sym2.map Fin.val '' (Graph (target x)).edgeSet ⊆ ↑keys.toFinset := by
    rintro _ ⟨w, hw, rfl⟩
    induction w using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases ((Graph (target x)).mem_edgeSet.mp hw).2 with h | h <;>
        obtain ⟨e, he, h⟩ := List.mem_map.mp h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · exact ⟨e, he, by simp [h₁, h₂]⟩
      · exact ⟨e, he, by rw [h₁, h₂, Sym2.map_mk, Sym2.eq_swap]⟩
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    Set.ncard_coe_finset] at h
  rw [Nat.card_fin]
  refine Nat.add_le_add_right (h.trans (keys.toFinset_card_le.trans ?_)) 1
  simpa [keys] using congrArg List.length (children x) |>.le

private theorem wellFormed (hw : MultipleChoiceMatching.WellFormed x) : WellFormed (target x) := by
  refine ⟨⟨?_, ?_⟩, tree x, ?_, Nat.add_pos_right _ hw.2.2⟩
  · apply List.Nodup.of_map Prod.fst
    change (((links x).map fun e => (e.1, e.2.1)).map Prod.fst).Nodup
    rw [List.map_map]
    change ((links x).map Prod.fst).Nodup
    rw [children]
    exact List.nodup_range
  · intro p hp
    obtain ⟨ha, hb⟩ := edge_bounds hp
    exact ⟨Nat.lt_succ_of_le (ha.le.trans hb), Nat.lt_succ_of_le hb, ha.ne,
      fun h => ha.asymm (edge_bounds h).1⟩
  · change ∀ p ∈ List.ofFn (requests x), _
    rw [requests, List.ofFn_fin_append, List.ofFn_fin_append]
    simp only [List.forall_mem_append, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      target, aLeaf, bLeaf, root]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
    · omega
    · have := vertex_bounds (vertex_mem (x := x) (i := i) (.inl rfl))
      omega
    · have := vertex_bounds (vertex_mem (x := x) (i := i) (.inr rfl))
      omega

/-! ### Reading the load off the unique paths -/

private theorem on_walk {a b : Fin (target x).1} {e : Triple}
    (p : (Graph (target x)).Walk a b) (hp : p.IsPath) :
    OnPath (target x) a.val b.val e.1 e.2.1 ↔ s(e.1, e.2.1) ∈ p.edges.map (Sym2.map Fin.val) := by
  constructor
  · rintro ⟨u, v, q, hu, hv, hq, he⟩
    obtain rfl := Fin.ext hu
    obtain rfl := Fin.ext hv
    rwa [(tree x).existsUnique_path _ _ |>.unique hq hp] at he
  · exact fun h => ⟨a, b, p, rfl, rfl, hp, h⟩

private theorem link_adj {u v : ℕ} {c : ℕ} (h : (u, v, c) ∈ links x)
    {hu : u < (target x).1} {hv : v < (target x).1} :
    (Graph (target x)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun he => (link_bounds h).1.ne (congrArg Fin.val he), Or.inl (List.mem_map_of_mem h)⟩

private theorem link_eq {e : Triple} (he : e ∈ links x) {u v c : ℕ} (h : (u, v, c) ∈ links x) :
    s(e.1, e.2.1) = s(u, v) ↔ e.1 = u := by
  constructor
  · intro hk
    rcases Sym2.eq_iff.mp hk with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · exact h
    · have h₃ := (link_bounds he).1
      have h₄ : u < v := (link_bounds h).1
      omega
  · intro hu
    have hn : ((links x).map Prod.fst).Nodup := by rw [children]; exact List.nodup_range
    rw [List.inj_on_of_nodup_map hn he h hu]

private theorem on_internal {e : Triple} (he : e ∈ links x) (i : Idx x) :
    OnPath (target x) (aLeaf i) (bLeaf i) e.1 e.2.1 ↔ e.1 = aLeaf i ∨ e.1 = bLeaf i := by
  have ha : (aLeaf i, branch i, 1) ∈ links x := mem_links.mpr (.inl ⟨i, rfl⟩)
  have hb : (bLeaf i, branch i, 1) ∈ links x := mem_links.mpr (.inr (.inl ⟨i, rfl⟩))
  have hc := branch_bounds i
  let a : Fin (target x).1 := ⟨aLeaf i, by simp only [target, root, aLeaf]; omega⟩
  let b : Fin (target x).1 := ⟨bLeaf i, by simp only [target, root, bLeaf]; omega⟩
  let c : Fin (target x).1 := ⟨branch i, Nat.lt_succ_of_lt hc.2⟩
  let p : (Graph (target x)).Walk a b := .cons (link_adj ha (hv := c.isLt))
    (.cons (link_adj hb).symm .nil)
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change [a, c, b].Nodup
    have ne : x.2.1 ≠ [] := List.ne_nil_of_mem (List.get_mem _ i)
    simp [a, b, c, aLeaf, bLeaf, Fin.ext_iff, ne]
    omega
  refine (on_walk (e := e) p hp).trans ?_
  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.map_mk, a, b]
  rw [@Sym2.eq_swap _ (branch i) (bLeaf i), link_eq he ha, link_eq he hb]

private theorem on_external {e : Triple} (he : e ∈ links x) (i : Idx x) {w v : ℕ}
    (hw : (w, branch i, 1) ∈ links x) (hsmall : w < 2 * x.2.1.length) (hv : v ∈ vertices x) :
    OnPath (target x) w (vertex x v) e.1 e.2.1 ↔
      e.1 = w ∨ e.1 = branch i ∨ e.1 = vertex x v := by
  obtain ⟨hc, hc'⟩ := branch_bounds i
  obtain ⟨hu, hu'⟩ := vertex_bounds hv
  have hcL : (branch i, root x, 2) ∈ links x :=
    mem_links.mpr (.inr (.inr (.inr ⟨_, hc, hc', rfl⟩)))
  have huL : (vertex x v, root x, 1) ∈ links x :=
    mem_links.mpr (.inr (.inr (.inl ⟨_, hu, hu', rfl⟩)))
  let a : Fin (target x).1 := ⟨w, by simp only [target]; omega⟩
  let c : Fin (target x).1 := ⟨branch i, Nat.lt_succ_of_lt hc'⟩
  let r : Fin (target x).1 := ⟨root x, Nat.lt_succ_self _⟩
  let b : Fin (target x).1 := ⟨vertex x v, by simp only [target]; omega⟩
  let p : (Graph (target x)).Walk a b := .cons (link_adj hw (hv := c.isLt))
    (.cons (link_adj hcL (hv := r.isLt)) (.cons (link_adj huL).symm .nil))
  have hp : p.IsPath := by
    simp [SimpleGraph.Walk.isPath_def, p, a, b, Fin.ext_iff]
    omega
  refine (on_walk (e := e) p hp).trans ?_
  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.map_mk, a, b]
  rw [@Sym2.eq_swap _ (root x) (vertex x v), link_eq he hw, link_eq he hcL, link_eq he huL]

private def load (p q r : Idx x → ℕ) (z : ℕ) (i : Idx x) :=
  (if z = aLeaf i ∨ z = bLeaf i then p i else 0) +
  (if z = aLeaf i ∨ z = branch i ∨ z = vertex x (row x i).1 then q i else 0) +
  (if z = bLeaf i ∨ z = branch i ∨ z = vertex x (row x i).2.1 then r i else 0)

private theorem flow_iff (x : Input) : IntegralMultiCommodityFlowTreesFeasible (target x) ↔
    ∃ p q r : Idx x → ℕ, (∀ e ∈ links x, ∑ i, load p q r e.1 i ≤ e.2.2) ∧
      x.2.1.length + x.2.2 ≤ ∑ i, (p i + q i + r i) := by
  classical
  let m := x.2.1.length
  let P (n : ℕ) (ps : Fin n → ℕ × ℕ) (f : Fin n → ℕ) :=
    (∀ e ∈ links x, ∑ j, (if OnPath (target x) (ps j).1 (ps j).2 e.1 e.2.1 then f j else 0)
      ≤ e.2.2) ∧ m + x.2.2 ≤ ∑ j, f j
  have reindex (n : ℕ) (ps : Fin n → ℕ × ℕ) (h : List.ofFn ps = List.ofFn (requests x)) :
      (∃ f, P n ps f) ↔ ∃ f, P _ (requests x) f := by
    obtain rfl : n = m + m + m := by simpa [m] using congrArg List.length h
    rw [List.ofFn_injective h]
  change (∃ f, P _ (List.ofFn (requests x)).get f) ↔ _
  rw [reindex _ _ (List.ofFn_get _)]
  have split : Function.Surjective (fun t : (Idx x → ℕ) × (Idx x → ℕ) × (Idx x → ℕ) =>
      Fin.append (Fin.append t.1 t.2.1) t.2.2) := by
    intro f
    refine ⟨(fun i => f ((i.castAdd m).castAdd m), fun i => f ((i.natAdd m).castAdd m),
      fun i => f (i.natAdd (m + m))), ?_⟩
    dsimp
    rw [Fin.append_castAdd_natAdd (f := fun i : Fin (m + m) => f (i.castAdd m)),
      Fin.append_castAdd_natAdd]
  rw [split.exists]
  simp only [Prod.exists]
  refine exists_congr fun p => exists_congr fun q => exists_congr fun r => ?_
  simp only [P, requests, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_add_distrib]
  refine and_congr_left fun _ => forall_congr' fun e => forall_congr' fun he => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := on_external he i (w := aLeaf i) (mem_links.mpr (.inl ⟨i, rfl⟩))
    (by unfold aLeaf; omega) (vertex_mem (i := i) (.inl rfl))
  have hr := on_external he i (w := bLeaf i) (mem_links.mpr (.inr (.inl ⟨i, rfl⟩)))
    (by unfold bLeaf; omega) (vertex_mem (i := i) (.inr rfl))
  simp only [load, on_internal he, hl, hr]

/-! ### The capacity constraints -/

private theorem private_loads (p q r : Idx x → ℕ) (j : Idx x) :
    (∑ i, load p q r (aLeaf j) i) = p j + q j ∧
    (∑ i, load p q r (bLeaf j) i) = p j + r j := by
  have small (i : Idx x) (z : ℕ) (hz : z < 2 * x.2.1.length) :
      load p q r z i = (if z = aLeaf i ∨ z = bLeaf i then p i else 0) +
        (if z = aLeaf i then q i else 0) + (if z = bLeaf i then r i else 0) := by
    have := branch_bounds i
    have := vertex_bounds (vertex_mem (i := i) (.inl rfl))
    have := vertex_bounds (vertex_mem (i := i) (.inr rfl))
    simp [load, show z ≠ branch i by omega, show z ≠ vertex x (row x i).1 by omega,
      show z ≠ vertex x (row x i).2.1 by omega]
  have ne (i k : Idx x) : aLeaf i ≠ bLeaf k := by unfold aLeaf bLeaf; omega
  have ae (i : Idx x) : aLeaf j = aLeaf i ↔ j = i := Fin.val_inj
  have be (i : Idx x) : bLeaf j = bLeaf i ↔ j = i := by simp [bLeaf, Fin.val_inj]
  constructor
  · simp [fun i => small i (aLeaf j) (by unfold aLeaf; omega), ne, ae, Finset.sum_add_distrib]
  · simp [fun i => small i (bLeaf j) (by unfold bLeaf; omega), fun i => (ne i j).symm, be,
      Finset.sum_add_distrib]

private theorem load_vertex (p q r : Idx x → ℕ) {z : ℕ}
    (hz : 2 * x.2.1.length ≤ z) (hz' : z < 4 * x.2.1.length) (i : Idx x) :
    load p q r z i = (if z = vertex x (row x i).1 then q i else 0) +
      (if z = vertex x (row x i).2.1 then r i else 0) := by
  have := branch_bounds i
  simp [load, show z ≠ aLeaf i by unfold aLeaf; omega, show z ≠ bLeaf i by unfold bLeaf; omega,
    show z ≠ branch i by omega]

private theorem load_branch (p q r : Idx x → ℕ) {z : ℕ} (hz : 4 * x.2.1.length ≤ z) (i : Idx x) :
    load p q r z i = if z = branch i then q i + r i else 0 := by
  have := vertex_bounds (vertex_mem (i := i) (.inl rfl))
  have := vertex_bounds (vertex_mem (i := i) (.inr rfl))
  unfold load aLeaf bLeaf
  split_ifs <;> omega

private theorem sum_bound {n k : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ k)
    (hu : ∀ i j, 0 < f i → 0 < f j → i = j) : ∑ i, f i ≤ k := by
  by_cases hp : ∃ i, 0 < f i
  · obtain ⟨i, hi⟩ := hp
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (hu j i h hi)]
    exact h i
  · push Not at hp
    simp [fun i => Nat.eq_zero_of_le_zero (hp i)]

private theorem route (hw : MultipleChoiceMatching.WellFormed x) (s : Finset (Idx x))
    (hk : x.2.2 ≤ s.card) (hc : Compatible x s) :
    IntegralMultiCommodityFlowTreesFeasible (target x) := by
  let p (i : Idx x) := if i ∈ s then 0 else 1
  let q (i : Idx x) := if i ∈ s then 1 else 0
  refine (flow_iff x).mpr ⟨p, q, q, ?_, ?_⟩
  · intro e he
    rcases mem_links.mp he with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨z, hz, hz', rfl⟩ | ⟨z, hz, _, rfl⟩
    · rw [(private_loads p q q j).1]
      by_cases h : j ∈ s <;> simp [p, q, h]
    · rw [(private_loads p q q j).2]
      by_cases h : j ∈ s <;> simp [p, q, h]
    · have used (i : Idx x) (hi : 0 < load p q q z i) :
          i ∈ s ∧ ∃ v, touches x i v ∧ z = vertex x v := by
        rw [load_vertex p q q hz hz'] at hi
        by_cases h : i ∈ s
        · refine ⟨h, ?_⟩
          by_cases h₁ : z = vertex x (row x i).1
          · exact ⟨_, .inl rfl, h₁⟩
          by_cases h₂ : z = vertex x (row x i).2.1
          · exact ⟨_, .inr rfl, h₂⟩
          simp [h₁, h₂] at hi
        · simp [q, h] at hi
      refine sum_bound (fun i => ?_) fun i j hi hj => ?_
      · have ne : vertex x (row x i).1 ≠ vertex x (row x i).2.1 := by
          intro heq
          exact (hw.2.1 _ (listed x i)).2.2.1 (rank_inj (vertex_mem (i := i) (.inl rfl))
            (vertex_mem (i := i) (.inr rfl)) (Nat.add_left_cancel heq))
        rw [load_vertex p q q hz hz']
        have hq : q i ≤ 1 := by unfold q; split <;> omega
        by_cases hh : z = vertex x (row x i).1
        · rw [ite_eq_left hh, ite_eq_right (hh.symm ▸ ne), Nat.add_zero]
          exact hq
        · rw [ite_eq_right hh, Nat.zero_add]
          split <;> omega
      · obtain ⟨hi, a, ha, h₁⟩ := used i hi
        obtain ⟨hj, b, hb, h₂⟩ := used j hj
        have : a = b := rank_inj (vertex_mem ha) (vertex_mem hb)
          (Nat.add_left_cancel (h₁.symm.trans h₂))
        exact hc i hi j hj (.inr ⟨a, ha, this.symm ▸ hb⟩)
    · simp only [load_branch p q q hz]
      refine sum_bound (fun i => ?_) fun i j hi hj => ?_
      · unfold q
        split_ifs <;> omega
      · have used (t : Idx x) (h : 0 < if z = branch t then q t + q t else 0) :
            z = branch t ∧ t ∈ s := by
          split at h
          · exact ⟨by assumption, by by_contra hn; simp [q, hn] at h⟩
          · omega
        obtain ⟨hi', hi⟩ := used i hi
        obtain ⟨hj', hj⟩ := used j hj
        exact hc i hi j hj (.inl (rank_inj (class_mem i) (class_mem j)
          (Nat.add_left_cancel (hi'.symm.trans hj'))))
  · have h (i) : p i + q i = 1 := by unfold p q; split <;> rfl
    simp only [h, Finset.sum_add_distrib, q, ← Finset.card_filter]
    simpa using hk

private theorem unique_of_capacity {n k : ℕ} {f : Fin n → ℕ} {i j : Fin n}
    (h : ∑ t, f t ≤ k) (hij : k < f i + f j) : i = j := by
  by_contra hne
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) (f := f) fun _ => Nat.zero_le _
  rw [Finset.sum_pair hne] at hle
  exact hij.not_ge (hle.trans h)

/-- Only a row using both external requests can contribute more than one unit. -/
private theorem extract_matching (hf : IntegralMultiCommodityFlowTreesFeasible (target x)) :
    ∃ s : Finset (Idx x), x.2.2 ≤ s.card ∧ Compatible x s := by
  obtain ⟨p, q, r, hc, hk⟩ := (flow_iff x).mp hf
  let s := Finset.univ.filter fun i => 0 < q i ∧ 0 < r i
  refine ⟨s, ?_, ?_⟩
  · have hle : ∑ i, (p i + q i + r i) ≤ ∑ i, (1 + if 0 < q i ∧ 0 < r i then 1 else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ha := hc (aLeaf i, branch i, 1) (mem_links.mpr (.inl ⟨i, rfl⟩))
      have hb := hc (bLeaf i, branch i, 1) (mem_links.mpr (.inr (.inl ⟨i, rfl⟩)))
      rw [(private_loads p q r i).1] at ha
      rw [(private_loads p q r i).2] at hb
      dsimp only at ha hb
      split <;> omega
    have h := hk.trans hle
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at h
    simpa [s, Idx] using h
  · intro i hi j hj h
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases h with h | ⟨v, hvi, hvj⟩
    · obtain ⟨ha, hb⟩ := branch_bounds i
      have he := hc (branch i, root x, 2) (mem_links.mpr (.inr (.inr (.inr ⟨_, ha, hb, rfl⟩))))
      have heq : branch i = branch j := by unfold branch; rw [h]
      apply unique_of_capacity he
      simp only [load_branch p q r ha, ↓reduceIte, ← heq]
      omega
    · obtain ⟨ha, hb⟩ := vertex_bounds (vertex_mem hvi)
      have he := hc (vertex x v, root x, 1) (mem_links.mpr (.inr (.inr (.inl ⟨_, ha, hb, rfl⟩))))
      have pos (t : Idx x) (ht : touches x t v) (h : 0 < q t ∧ 0 < r t) :
          0 < load p q r (vertex x v) t := by
        rw [load_vertex p q r ha hb]
        rcases ht with h | h <;> rw [h] <;> split_ifs <;> omega
      apply unique_of_capacity he
      have := pos i hvi hi
      have := pos j hvj hj
      dsimp only
      omega

/-! ### Polynomial time on the canonical encodings -/

private theorem polyRank : PolyRaw (fun t : List ℕ × ℕ => rank t.1 t.2) := by
  have h := PolyRaw.listFlatMap (h := fun t : List ℕ × ℕ => t.1)
    (f := fun t a => if decide (a < t.2) then [a] else []) PolyRaw.fst
    (((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natLt).ite
      PolyRaw.snd.singleton PolyRaw.nil)
  refine (h.comp PolyRaw.length).congr ?_
  rintro ⟨l, a⟩
  simp only [rank]
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    by_cases h : b < a <;> simp [h, Nat.add_comm]

private theorem polyRows {α : Type} [BitstringEncoding α] {f : Input → Triple × ℕ → α}
    (hf : PolyRaw (fun t : Input × Triple × ℕ => f t.1 t.2)) :
    PolyRaw (fun x => List.ofFn fun i : Idx x => f x (row x i, i.val)) := by
  refine (PolyRaw.listMapIdx (h := fun x : Input => x.2.1) (f := f)
    (PolyRaw.snd.comp PolyRaw.fst) hf).congr fun x => ?_
  apply List.ext_getElem <;> simp [row, Idx]

private theorem polyTarget : PolyRaw target := by
  have he : PolyRaw (fun x : Input => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hm := he.comp PolyRaw.length
  have hr : PolyRaw root := (PolyRaw.const 5).natMul hm
  have hv : PolyRaw vertices :=
    (PolyRaw.listMap (f := fun _ (e : Triple) => e.1) he (PolyRaw.snd.comp PolyRaw.fst)).append
      (PolyRaw.listMap (f := fun _ (e : Triple) => e.2.1) he
        (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hc : PolyRaw classes := PolyRaw.listMap (f := fun _ (e : Triple) => e.2.2) he
    (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))
  have hx : PolyRaw (fun t : Input × Triple × ℕ => t.1) := PolyRaw.fst
  have hi : PolyRaw (fun t : Input × Triple × ℕ => t.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have ht : PolyRaw (fun t : Input × Triple × ℕ => t.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hb := (hx.comp hm).natAdd hi
  have hbranch := ((PolyRaw.const 4).natMul (hx.comp hm)).natAdd
    (((hx.comp hc).pair (ht.comp (PolyRaw.snd.comp PolyRaw.snd))).comp polyRank)
  have hvtx := (PolyRaw.const 2).natMul (hx.comp hm)
  have hl : PolyRaw links := by
    have ha := polyRows (f := fun x e => (e.2,
      4 * x.2.1.length + rank (classes x) e.1.2.2, 1))
      (hi.pair (hbranch.pair (PolyRaw.const 1)))
    have hb' := polyRows (f := fun x e => (x.2.1.length + e.2,
      4 * x.2.1.length + rank (classes x) e.1.2.2, 1))
      (hb.pair (hbranch.pair (PolyRaw.const 1)))
    have spoke (k c : ℕ) {l : Input → List ℕ} (hl : PolyRaw l) :
        PolyRaw (fun x => (l x).map (fun j => (k * x.2.1.length + j, root x, c))) :=
      PolyRaw.listMap (f := fun x j => (k * x.2.1.length + j, root x, c)) hl
        ((((PolyRaw.const k).natMul (PolyRaw.fst.comp hm)).natAdd PolyRaw.snd).pair
          ((PolyRaw.fst.comp hr).pair (PolyRaw.const c)))
    exact ((ha.append hb').append (spoke 2 1 (hv.comp PolyRaw.rangeLength))).append
      (spoke 4 2 (he.comp PolyRaw.rangeLength))
  have hp : PolyRaw (fun x => List.ofFn (requests x)) := by
    simp only [requests, List.ofFn_fin_append]
    have ha := polyRows (f := fun x e => (e.2, x.2.1.length + e.2)) (hi.pair hb)
    have hu := polyRows (f := fun x e => (e.2, vertex x e.1.1))
      (hi.pair (hvtx.natAdd (((hx.comp hv).pair (ht.comp PolyRaw.fst)).comp polyRank)))
    have hw := polyRows (f := fun x e => (x.2.1.length + e.2, vertex x e.1.2.1))
      (hb.pair (hvtx.natAdd (((hx.comp hv).pair (ht.comp (PolyRaw.snd.comp PolyRaw.fst))).comp
        polyRank)))
    exact (ha.append hu).append hw
  exact (hr.comp PolyRaw.succ).pair (hl.pair (hp.pair
    (hm.natAdd (PolyRaw.snd.comp PolyRaw.snd))))

/-- **SAT reduces to INTEGRAL K-MULTICOMMODITY FLOW ON TREES.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM INTEGRAL K-MULTICOMMODITY FLOW ON
TREES (APX-complete, by a transformation from MAXIMUM 3-DIMENSIONAL MATCHING, even with edge
capacities 1 and 2), citing Garg, Vazirani and Yannakakis (1997); the NP-hardness of this decision
version is derived from it. -/
public theorem satDec_polyManyOneRed_integralMultiCommodityFlowTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec integralMultiCommodityFlowTreesDec := by
  classical
  obtain ⟨f, hf, h⟩ := MultipleChoiceMatchingBipartite.exists_wellFormed_sat_reduction
  obtain ⟨g, hg, henc⟩ := polyTarget
  refine ⟨g ∘ f, ComplexityTheory.IsPolyTime.comp hf hg, fun b => ?_⟩
  obtain ⟨x, hx, hw, hdec⟩ := h b
  rw [hdec, Function.comp_apply, hx, henc, Bool.eq_iff_iff]
  simp only [MultipleChoiceMatchingBipartite.multipleChoiceMatchingBipartiteDec,
    integralMultiCommodityFlowTreesDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    wellFormed hw.1, true_and, matching_iff hw.1]
  exact ⟨fun ⟨s, hk, hc⟩ => route hw.1 s hk hc, extract_matching⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
