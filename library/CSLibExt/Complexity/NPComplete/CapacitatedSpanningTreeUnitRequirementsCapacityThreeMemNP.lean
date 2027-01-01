/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThreeDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Verifying a capacitated spanning tree with unit requirements and capacities three

Orient the edges of a spanning tree towards the root. When every requirement outside the root is 1
and every capacity is 3, the capacity condition says that at most three vertices lie below each
edge, so three steps to the parent lead from every vertex to the root. A certificate is a list whose
entry at a vertex is its parent, where the root counts as its own parent.

* `IsParent`: the conditions on a parent function. A well-formed instance with such a function is
  feasible (`feasible_of_isParent`), and a well-formed feasible instance has one
  (`exists_isParent`).
* `check`: the test of a certificate on decoded values. `check_iff` states it through `IsParent`,
  and `polyCheck` shows that it is raw polynomial-time
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `check_sound`: an instance with an accepted certificate is well formed and feasible.
* `check_complete`: a well-formed feasible instance has an accepted certificate whose encoding has
  at most `N²` bits, for `N` the length of the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree

open MetaMathlibExt BitstringEncoding SimpleGraph
open Cslib.Complexity.PolyTimeKit Cslib.Complexity.PolynomialEncoding FrameLoop
open CapacitatedSpanningTree (CapacitatedSpanningTreeInstance CapacitatedSpanningTreeFeasible
  Graph endpoints entry capacity edgeLength)

private abbrev Inst := CapacitatedSpanningTreeInstance

/-! ### The edge list -/

private theorem graph_adj {i : Inst} {u v : Fin i.1} : (Graph i).Adj u v ↔
    u ≠ v ∧ ((u.val, v.val) ∈ endpoints i ∨ (v.val, u.val) ∈ endpoints i) :=
  fromRel_adj _ _ _

/-- In a well-formed instance every edge of the graph has capacity 3. -/
private theorem capacity_eq {i : Inst} (hw : WellFormed i) {e : Sym2 (Fin i.1)}
    (he : e ∈ (Graph i).edgeSet) : capacity i e = 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold capacity
    cases h : entry i s(u, v) with
    | some t => exact hw.2.1 t (List.mem_of_find?_eq_some h)
    | none =>
      rcases (graph_adj.mp he).2 with h' | h' <;>
        obtain ⟨t, ht, e⟩ := List.mem_map.mp h' <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e <;>
        exact absurd (by simp [h₁, h₂]) (List.find?_eq_none.mp h t ht)

/-- In a well-formed instance no entry is a loop, so a loop has length 0. -/
private theorem edgeLength_loop {i : Inst} (hw : WellFormed i) (v : Fin i.1) :
    edgeLength i s(v, v) = 0 := by
  have h : entry i s(v, v) = none := List.find?_eq_none.mpr fun t ht h => by
    have h : s(v.val, v.val) = s(t.1, t.2.1) := of_decide_eq_true h
    have hne : t.1 ≠ t.2.1 := (hw.1.1.2 _ (List.mem_map_of_mem ht)).2.2.1
    rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact hne (by omega)
  rw [edgeLength, h]
  rfl

/-! ### Parent functions -/

/-- The conditions on a function `p` that sends the root `r` to itself and every other vertex to its
parent: three steps of `p` lead from every vertex to `r`, every `v ≠ r` is adjacent to `p v`, every
`x ≠ r` is reached in at most two steps from at most three vertices, and the lengths of the pairs
`{v, p v}` over all vertices `v` sum to at most the bound. -/
private structure IsParent (i : Inst) (r : Fin i.1) (p : Fin i.1 → Fin i.1) : Prop where
  root : p r = r
  three v : p (p (p v)) = r
  adj v : v ≠ r → (Graph i).Adj v (p v)
  small x : x ≠ r → (Finset.univ.filter fun u => u = x ∨ p u = x ∨ p (p u) = x).card ≤ 3
  cost : ∑ v, edgeLength i s(v, p v) ≤ i.2.2.2.2

/-- If three steps of `p` lead from every vertex to `r`, then the pairs `{v, p v}` for `v ≠ r` are
distinct. -/
private theorem parent_injOn {n : ℕ} {r : Fin n} {p : Fin n → Fin n}
    (h3 : ∀ v, p (p (p v)) = r) :
    Set.InjOn (fun v => s(v, p v)) (Finset.univ.erase r : Finset (Fin n)) := by
  intro u hu v _ h
  rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h
  · have := h3 v
    rw [← h, h', ← h] at this
    exact absurd this (Finset.ne_of_mem_erase hu)

/-- If a well-formed instance has a function `p` with `IsParent`, where `r` is the specified vertex,
then it is feasible: the pairs `{v, p v}` for `v ≠ r` are the edges of a suitable spanning tree. -/
private theorem feasible_of_isParent {i : Inst} (hw : WellFormed i) {r : Fin i.1}
    (hr : r.val = i.2.2.1) {p : Fin i.1 → Fin i.1} (hp : IsParent i r p) :
    CapacitatedSpanningTreeFeasible i := by
  classical
  obtain rfl : r = ⟨i.2.2.1, hw.1.2.1⟩ := Fin.ext hr
  set r : Fin i.1 := ⟨i.2.2.1, hw.1.2.1⟩
  have inj := parent_injOn hp.three
  let T : SimpleGraph (Fin i.1) := fromRel fun u v => p u = v
  have adj {v} (hv : v ≠ r) : T.Adj v (p v) := ⟨(hp.adj v hv).ne, .inl rfl⟩
  have edges {e} : e ∈ T.edgeSet ↔ ∃ x, x ≠ r ∧ s(x, p x) = e := by
    refine ⟨?_, fun ⟨x, hx, he⟩ => he ▸ adj hx⟩
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      have hne {a b : Fin i.1} (h : p a = b) (hab : a ≠ b) : a ≠ r := by
        rintro rfl
        exact hab (hp.root ▸ h)
      obtain ⟨h, h' | h'⟩ : u ≠ v ∧ (p u = v ∨ p v = u) := h
      · exact ⟨u, hne h' h, by rw [h']⟩
      · exact ⟨v, hne h' h.symm, by rw [h', Sym2.eq_swap]⟩
  have hfin (_ : Fintype T.edgeSet) :
      T.edgeFinset = (Finset.univ.erase r).image fun v => s(v, p v) := by
    ext e
    simp [edges]
  have hTG : T ≤ Graph i := edgeSet_subset_edgeSet.mp fun e he => by
    obtain ⟨x, hx, rfl⟩ := edges.mp he
    exact hp.adj x hx
  -- The walk from `u` to the root along `p` has at most three edges.
  have step (v) (w : T.Walk (p v) r) : ∃ w' : T.Walk v r, ∀ e ∈ w'.edges,
      (v ≠ r ∧ e = s(v, p v)) ∨ e ∈ w.edges := by
    rcases eq_or_ne v r with h | h
    · exact ⟨Walk.nil.copy h.symm rfl, by simp⟩
    · exact ⟨.cons (adj h) w, by simp [h]⟩
  have walk (u) : ∃ w : T.Walk u r, ∀ e ∈ w.edges, ∃ x, x ≠ r ∧ e = s(x, p x) ∧
      (u = x ∨ p u = x ∨ p (p u) = x) := by
    obtain ⟨w₃, h₃⟩ := step (p (p u)) (Walk.nil.copy (hp.three u).symm rfl)
    obtain ⟨w₂, h₂⟩ := step (p u) w₃
    obtain ⟨w₁, h₁⟩ := step u w₂
    refine ⟨w₁, fun e he => ?_⟩
    rcases h₁ e he with ⟨h, h'⟩ | he
    · exact ⟨_, h, h', .inl rfl⟩
    rcases h₂ e he with ⟨h, h'⟩ | he
    · exact ⟨_, h, h', .inr (.inl rfl)⟩
    rcases h₃ e he with ⟨h, h'⟩ | he
    · exact ⟨_, h, h', .inr (.inr rfl)⟩
    · simp at he
  have : Nonempty (Fin i.1) := ⟨r⟩
  have ht : T.IsTree := isTree_iff_connected_and_card.mpr
    ⟨⟨fun u v => (walk u).choose.reachable.trans (walk v).choose.reachable.symm⟩, by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hfin _, Finset.card_image_of_injOn inj,
        Finset.card_erase_add_one (Finset.mem_univ r), Nat.card_eq_fintype_card, Finset.card_univ]⟩
  refine ⟨hw.1.2.1, T, hTG, ht, ?_, fun e he => ?_⟩
  · refine le_trans ?_ hp.cost
    rw [hfin _, Finset.sum_image inj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · rw [capacity_eq hw (edgeSet_mono hTG he)]
    obtain ⟨x, hx, rfl⟩ := edges.mp he
    have key (u) (h : ∃ q : T.Walk u r, q.IsPath ∧ s(x, p x) ∈ q.edges) :
        u = x ∨ p u = x ∨ p (p u) = x := by
      obtain ⟨q, hq, hqe⟩ := h
      obtain ⟨w, h⟩ := walk u
      rw [(ht.existsUnique_path u r).unique hq w.bypass_isPath] at hqe
      obtain ⟨y, hy, hxy, h⟩ := h _ (w.edges_bypass_subset_edges hqe)
      rwa [inj (by simp [hx]) (by simp [hy]) hxy]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun u hu => ?_).trans ?_
    · refine (hw.2.2 u u.2 fun h => ?_).le
      obtain rfl : u = r := Fin.ext h
      have := key _ (Finset.mem_filter.mp hu).2
      simp only [hp.root, or_self] at this
      exact hx this.symm
    · rw [smul_eq_mul, mul_one]
      exact (Finset.card_le_card (Finset.monotone_filter_right _ fun u _ => key u)).trans
        (hp.small x hx)

/-- A well-formed feasible instance has a function with `IsParent` for the specified vertex `r`. In
a spanning tree that solves the instance, it sends `v ≠ r` to a neighbour closer to `r`. -/
private theorem exists_isParent {i : Inst} (hw : WellFormed i)
    (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ (r : Fin i.1) (p : Fin i.1 → Fin i.1), r.val = i.2.2.1 ∧ IsParent i r p := by
  classical
  obtain ⟨hr, T, hTG, ht, hsum, hc⟩ := hf
  set r : Fin i.1 := ⟨i.2.2.1, hr⟩
  have hex (v) : ∃ u, (v = r → u = r) ∧ (v ≠ r → T.Adj v u ∧ T.dist r u + 1 = T.dist r v) := by
    by_cases h : v = r
    · exact ⟨r, by simp [h]⟩
    · obtain ⟨u, hu⟩ := exists_parent ht.connected h
      exact ⟨u, by simp [h, hu]⟩
  choose p hp0 hp using hex
  have root := hp0 r rfl
  have pne {u} (h : p u ≠ r) : u ≠ r := fun e => h (hp0 u e)
  have len {u} (hu : u ≠ r) : T.dist (p u) r + 1 = T.dist u r := by
    rw [dist_comm, (hp u hu).2, dist_comm]
  -- The vertices below the edge from `x` to `p x`.
  let U (x) := Finset.univ.filter fun u => ∃ q : T.Walk u r, q.IsPath ∧ s(x, p x) ∈ q.edges
  have hU {x} (hx : x ≠ r) : (U x).card ≤ 3 := by
    have he : s(x, p x) ∈ T.edgeSet := (hp x hx).1
    refine le_trans ?_ ((hc _ he).trans (capacity_eq hw (edgeSet_mono hTG he)).le)
    rw [← mul_one (U x).card]
    refine Finset.card_nsmul_le_sum _ _ 1 fun u hu => (hw.2.2 u u.2 fun h => ?_).ge
    obtain ⟨q, hq, he⟩ := (Finset.mem_filter.mp hu).2
    obtain rfl : u = r := Fin.ext h
    simp [Walk.edges_eq_nil.mpr (Walk.isPath_iff_nil.mp hq)] at he
  -- `S x u`: a shortest walk from `u` to the root uses the edge from `x` to `p x`.
  let S (x u) := ∃ q : T.Walk u r, q.length = T.dist u r ∧ s(x, p x) ∈ q.edges
  have hSU {x u} (h : S x u) : u ∈ U x := by
    obtain ⟨q, hq, h⟩ := h
    simpa [U] using ⟨q, q.isPath_of_length_eq_dist hq, h⟩
  have self {x} (hx : x ≠ r) : S x x := by
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist (p x) r
    exact ⟨.cons (hp x hx).1 q, by rw [Walk.length_cons, hq, len hx], by simp⟩
  have up {x u} (hu : u ≠ r) (h : S x (p u)) : S x u := by
    obtain ⟨q, hq, h⟩ := h
    exact ⟨.cons (hp u hu).1 q, by rw [Walk.length_cons, hq, len hu], by simp [h]⟩
  have three v : p (p (p v)) = r := by
    by_contra h
    have h₂ := pne h
    have h₁ := pne h₂
    have h₀ := pne h₁
    have l₀ := len h₀
    have l₁ := len h₁
    have l₂ := len h₂
    have s₂ := up h₂ (self h)
    have s₁ := up h₁ s₂
    have hsub : ({v, p v, p (p v), p (p (p v))} : Finset (Fin i.1)) ⊆ U (p (p (p v))) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hSU (up h₀ s₁), hSU s₁, hSU s₂, hSU (self h)⟩
    have ne {a b : Fin i.1} (h : T.dist b r < T.dist a r) : a ≠ b := fun e => h.ne (e ▸ rfl)
    have := (Finset.card_le_card hsub).trans (hU h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] at this
    · omega
    · exact ne (by omega)
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ⟨ne (by omega), ne (by omega)⟩
    · exact ⟨ne (by omega), ne (by omega), ne (by omega)⟩
  refine ⟨r, p, rfl, root, three, fun v hv => hTG (hp v hv).1, fun x hx => ?_, ?_⟩
  · refine (Finset.card_le_card fun u hu => ?_).trans (hU hx)
    rcases (Finset.mem_filter.mp hu).2 with rfl | rfl | rfl
    · exact hSU (self hx)
    · exact hSU (up (pne hx) (self hx))
    · exact hSU (up (pne (pne hx)) (up (pne hx) (self hx)))
  · refine le_trans ?_ hsum
    rw [← Finset.sum_erase _ (a := r) (by rw [root]; exact edgeLength_loop hw r),
      ← Finset.sum_image (f := edgeLength i) (parent_injOn three)]
    refine Finset.sum_le_sum_of_subset fun e he => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hp v (Finset.ne_of_mem_erase hv)).1

/-! ### The check -/

/-- The length of the first entry that joins `u` and `v`, or `0` when there is none. -/
private def cost (i : Inst) (u v : ℕ) : ℕ :=
  ((i.2.1.filter fun t => (decide (u = t.1) && decide (v = t.2.1)) ||
    (decide (u = t.2.1) && decide (v = t.1))).headD (0, 0, 0, 0)).2.2.2

/-- The check of a certificate `c`, whose entry at `v` is read as the parent of `v`. The requirement
list has one entry per vertex, so its positions are the vertices. -/
private def check (i : Inst) (c : List ℕ) : Bool :=
  decide (i.2.2.1 < i.1) && decide (i.2.2.2.1.length = i.1) &&
  decide ((endpoints i).dedup = endpoints i) &&
  (endpoints i).all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ endpoints i)) &&
  i.2.1.all (fun t => decide (t.2.2.1 = 3)) &&
  decide (c.getD i.2.2.1 0 = i.2.2.1) &&
  (List.range i.2.2.2.1.length).all (fun v => decide (c.getD v 0 < i.1) &&
    decide (c.getD (c.getD (c.getD v 0) 0) 0 = i.2.2.1) &&
    (decide (v = i.2.2.1) || (decide (i.2.2.2.1.getD v 0 = 1) &&
      (decide ((v, c.getD v 0) ∈ endpoints i) || decide ((c.getD v 0, v) ∈ endpoints i)) &&
      decide (((List.range i.2.2.2.1.length).filter fun u => decide (u = v) ||
        decide (c.getD u 0 = v) || decide (c.getD (c.getD u 0) 0 = v)).length < 4)))) &&
  decide (((List.range i.2.2.2.1.length).map fun v => cost i v (c.getD v 0)).sum < i.2.2.2.2 + 1)

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : Inst × List ℕ => check z.1 z.2 := by
  unfold check cost endpoints
  fun_prop

private theorem cost_eq (i : Inst) (u v : Fin i.1) : cost i u v = edgeLength i s(u, v) := by
  have : (fun t : ℕ × ℕ × ℕ × ℕ => (decide (u.val = t.1) && decide (v.val = t.2.1)) ||
      (decide (u.val = t.2.1) && decide (v.val = t.1))) =
      fun t => decide (s(u, v).map Fin.val = s(t.1, t.2.1)) := by
    ext t
    simp
  rw [cost, List.headD_eq_head?_getD, List.head?_filter, edgeLength, entry, this]
  cases i.2.1.find? _ <;> rfl

/-- If `r` is the specified vertex and the entry of `c` at each vertex `v` is the vertex `p v`, then
the check of `c` passes exactly when the instance is well formed and `p` satisfies `IsParent`. -/
private theorem check_iff {i : Inst} {c : List ℕ} {r : Fin i.1} (hr : r.val = i.2.2.1)
    {p : Fin i.1 → Fin i.1} (hc : ∀ v : Fin i.1, c.getD v 0 = p v) :
    check i c = true ↔ WellFormed i ∧ IsParent i r p := by
  have small (x : Fin i.1) : ((List.range i.1).filter fun u => decide (u = x.val) ||
      decide (c.getD u 0 = x) || decide (c.getD (c.getD u 0) 0 = x)).length =
      (Finset.univ.filter fun u => u = x ∨ p u = x ∨ p (p u) = x).card := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
    simp only [Function.comp_def, hc, Fin.val_inj, ← Bool.decide_or, or_assoc]
    rfl
  have sum : ((List.range i.1).map fun v => cost i v (c.getD v 0)).sum =
      ∑ v, edgeLength i s(v, p v) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
    simp only [Function.comp_def, hc, cost_eq]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, Nat.lt_succ_iff,
    and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₀, h₆, h₇⟩
    rw [h₂] at h₆ h₇
    have h (v : Fin i.1) := h₆ v v.2
    simp only [hc, small, ← hr, Fin.val_inj] at h h₀
    refine ⟨⟨⟨⟨h₃, h₄⟩, h₁, h₂⟩, h₅, fun v hv hne => ((h₆ v hv).2.2.resolve_left hne).1⟩,
      h₀, fun v => (h v).2.1, fun v hv => ?_, fun v hv => ((h v).2.2.resolve_left hv).2.2,
      sum ▸ h₇⟩
    have := ((h v).2.2.resolve_left hv).2.1
    refine graph_adj.mpr ⟨fun e => ?_, this⟩
    rw [← e, or_self] at this
    exact (h₄ _ this).2.2.1 rfl
  · rintro ⟨⟨⟨⟨h₃, h₄⟩, h₁, h₂⟩, h₅, h₆⟩, hp⟩
    rw [h₂, sum]
    refine ⟨h₁, rfl, h₃, h₄, h₅, by rw [← hr, hc, hp.root], fun v hv => ?_, hp.cost⟩
    lift v to Fin i.1 using hv
    simp only [hc, small, ← hr, Fin.val_inj]
    exact ⟨(p v).2, hp.three v, or_iff_not_imp_left.mpr fun h =>
      ⟨h₆ v v.2 (hr ▸ Fin.val_ne_iff.mpr h), (graph_adj.mp (hp.adj v h)).2, hp.small v h⟩⟩

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound (i : Inst) (c : List ℕ) (h : check i c = true) :
    WellFormed i ∧ CapacitatedSpanningTreeFeasible i := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at h'
  obtain ⟨hr, hn, -, -, -, -, hp, -⟩ := h'
  obtain ⟨hw, hp⟩ := (check_iff (r := ⟨_, hr⟩) rfl
    (p := fun v => ⟨_, (hp v (v.2.trans_eq hn.symm)).1⟩) fun _ => rfl).mp h
  exact ⟨hw, feasible_of_isParent hw rfl hp⟩

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding has
at most `N²` bits, for `N` the length of the canonical encoding of the instance. -/
private theorem check_complete (i : Inst) (h : WellFormed i ∧ CapacitatedSpanningTreeFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨r, p, hr, hp⟩ := exists_isParent h.1 h.2
  refine ⟨List.ofFn fun v => (p v).val, (check_iff hr (p := p) fun v => by simp).mpr ⟨h.1, hp⟩, ?_⟩
  have h₁ : (bitEncode (List.ofFn fun v => (p v).val)).length ≤ _ :=
    length_bitEncode_list_le (m := (bitEncode i.1).length) fun a ha => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      simpa only [BinaryNatEncoding.length_bitEncode] using Nat.size_le_size (p v).2.le
  have h₂ := length_le_length_bitEncode i.2.2.2.1
  rw [h.1.1.2.2] at h₂
  rw [List.length_ofFn] at h₁
  refine h₁.trans ?_
  simp only [pow_two, length_bitEncode_prod]
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Membership in NP -/

/-- **CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTreeUnitRequirementsCapacityThree_mem_NP :
    capacitatedSpanningTreeUnitRequirementsCapacityThreeDec ∈ Cslib.Complexity.NP := by
  have n := polyCanonical_nat
  have n' := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod n (polyCanonical_prod (polyCanonical_list (polyCanonical_prod n
      (polyCanonical_prod n (polyCanonical_prod n n)))) (polyCanonical_prod n
        (polyCanonical_prod (polyCanonical_list n) n))))
    (polyDecodable_prod n' (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n'
      (polyDecodable_prod n' (polyDecodable_prod n' n')))) (polyDecodable_prod n'
        (polyDecodable_prod (polyDecodable_list n') n'))))
    (polyCanonical_list n) (polyDecodable_list n') (fun x => ?_) polyCheck check_sound
    (Polynomial.X ^ 2) fun i h => by simpa using check_complete i h
  cases h : bitDecode (α := Inst) x <;>
    simp [capacitatedSpanningTreeUnitRequirementsCapacityThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree
