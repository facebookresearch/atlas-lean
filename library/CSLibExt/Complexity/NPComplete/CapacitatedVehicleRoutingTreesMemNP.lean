/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Capacitated vehicle routing on trees belongs to NP

For a well-formed, feasible instance on `n` vertices, `complete` records only vehicles assigned
positive demand. Cutting each walk at the first visit to each required vertex and replacing the
intervening segments by paths bounds the number of edges by `(n + 1) * n` without increasing the
cost. This matters when edges or the distance coefficient are free.

* `TreeCheck` checks simplicity directly on the input edges and requires one weight per vertex.
  Each nondepot vertex must have a neighbour with a smaller depth label. This gives connectivity,
  and the edge count then characterises a tree.
* `Fleet` checks the running budgets and loads of the routes. Pickup marks must cover each
  positive demand. Multiple marks are harmless: assigning each demand to just one marked route
  cannot increase any load. Each move is charged the distance coefficient times its edge length.
* `polyAccept` proves that the checks on decoded values run in polynomial time. `certBound`
  bounds the encoded length of the witness built by `complete` in terms of the canonical input
  length. `mem_NP_of_polyRaw` handles arbitrary bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := CapacitatedVehicleRoutingTreesInstance

/-- Each consecutive pair from `a` through `l` to `b` satisfies `R`. -/
private def Span {A : Type} (R : A → A → Prop) (a : A) (l : List A) (b : A) : Prop :=
  ∀ p ∈ (a :: l).zip (l ++ [b]), R p.1 p.2

private theorem span_nil {A : Type} {R : A → A → Prop} {a b : A} :
    Span R a [] b ↔ R a b := by simp [Span]

private theorem span_cons {A : Type} {R : A → A → Prop} {a b c : A} {l : List A} :
    Span R a (c :: l) b ↔ R a c ∧ Span R c l b := by
  simp only [Span, List.cons_append, List.zip_cons_cons, List.forall_mem_cons]

/-! ### The decoded certificate -/

/-- A stop records the vertex, residual load and travel cost, a pickup flag and the charge for
arriving at this stop. -/
private abbrev Stop := ℕ × ℕ × ℕ × ℕ × ℕ

private def blank (u q b : ℕ) : Stop := (u, q, b, 0, 0)

private def Joins (u v : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1)

private def Step (i : Inst) (p q : Stop) : Prop :=
  ((p.1 = q.1 ∧ q.2.2.2.2 = 0) ∨ ∃ e ∈ i.2.1, Joins p.1 q.1 e ∧
    i.2.2.2.2.2.1 * e.2.2 = q.2.2.2.2) ∧
  q.2.2.1 + q.2.2.2.2 = p.2.2.1 ∧
  ((q.2.2.2.1 = 0 ∧ q.2.1 = p.2.1) ∨
    (q.2.2.2.1 = 1 ∧ q.2.1 + i.2.2.1.getD q.1 0 = p.2.1))

/-- Budgets before the route, after paying for the vehicle, and after the route;
then the load, travel cost and stops. -/
private abbrev Route := ℕ × ℕ × ℕ × ℕ × ℕ × List Stop

private def depot (b : ℕ) : Route := (b, 0, b, 0, 0, [])

private def RouteOk (i : Inst) (r : Route) : Prop :=
  r.2.1 + i.2.2.2.2.1 = r.1 ∧ r.2.2.1 + r.2.2.2.2.1 = r.2.1 ∧
  ¬ i.2.2.2.1 < r.2.2.2.1 ∧
  Span (Step i) (blank 0 r.2.2.2.1 r.2.2.2.2.1) r.2.2.2.2.2 (blank 0 0 0)

private def Marked (l : List Stop) (u : ℕ) : Prop := ∃ q ∈ l, q.1 = u ∧ q.2.2.2.1 = 1

private def Picks (r : Route) (u : ℕ) : Prop := Marked r.2.2.2.2.2 u

private def Link (r s : Route) : Prop := r.2.2.1 = s.1

private def Fleet (i : Inst) (b : ℕ) (rs : List Route) : Prop :=
  (¬ i.2.2.2.2.2.2 < b) ∧ Span Link (depot b) rs (depot 0) ∧
  (∀ r ∈ rs, RouteOk i r) ∧
  ∀ u ∈ List.range i.2.2.1.length, i.2.2.1.getD u 0 = 0 ∨ ∃ r ∈ rs, Picks r u

private def Simple (i : Inst) : Prop :=
  (endpoints i).Nodup ∧ ∀ e ∈ endpoints i,
    e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ endpoints i

-- Enumerate vertices by the length of the weight list, not the untrusted binary vertex count.
private def TreeCheck (i : Inst) (ds : List ℕ) : Prop :=
  Simple i ∧ (endpoints i).length + 1 = i.1 ∧ i.2.2.1.length = i.1 ∧
  ∀ u ∈ List.range i.2.2.1.length, u = 0 ∨ ∃ v ∈ List.range i.2.2.1.length,
    ds.getD v 0 < ds.getD u 0 ∧ ∃ e ∈ i.2.1, Joins u v e

private abbrev Cert := List ℕ × ℕ × List Route

private def Accept (i : Inst) (c : Cert) : Prop :=
  TreeCheck i c.1 ∧ Fleet i c.2.1 c.2.2

attribute [local fun_prop] PolyRaw.zip

open Classical in
private theorem polyAccept : PolyRaw fun z : Inst × Cert => decide (Accept z.1 z.2) := by
  simp only [Accept, TreeCheck, Simple, endpoints, ← List.dedup_eq_self, Fleet, RouteOk, Step,
    Picks, Marked, Joins, Link, blank, depot, Span, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Verifying the tree -/

open SimpleGraph

private theorem simple_iff (i : Inst) :
    Simple i ↔ (endpoints i).Nodup ∧
      ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i := by
  simp only [Simple, endpoints, List.forall_mem_map]

private theorem edge_count {i : Inst} (h : Simple i) :
    Nat.card (Graph i).edgeSet = (endpoints i).length := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← List.toFinset_card_of_nodup h.1]
  symm
  have H := fun e (he : e ∈ (endpoints i).toFinset) => h.2 e (List.mem_toFinset.mp he)
  refine Finset.card_bij (fun e he => s((⟨e.1, (H e he).1⟩ : Fin i.1),
    (⟨e.2, (H e he).2.1⟩ : Fin i.1))) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    exact ⟨fun heq => (H e he).2.2.1 (congrArg Fin.val heq), .inl (List.mem_toFinset.mp he)⟩
  · intro e he f hf heq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at heq
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact ((H e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf)).elim
  · rintro ⟨u, v⟩ huv
    rw [mem_edgeFinset, mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at huv
    rcases huv.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem adj_joins {i : Inst} {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, Joins u v e := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at h
  rcases h.2 with h | h
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, .inl (Prod.mk.inj h'.symm)⟩
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, .inr (Prod.mk.inj h'.symm).symm⟩

private theorem joins_adj {i : Inst} (h : Simple i) {u v : Fin i.1} {e : ℕ × ℕ × ℕ}
    (he : e ∈ i.2.1) (hj : Joins u v e) : (Graph i).Adj u v := by
  have hem : (e.1, e.2.1) ∈ endpoints i := List.mem_map.mpr ⟨e, he, rfl⟩
  have hn := (h.2 _ hem).2.2.1
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Ne, ← Fin.val_inj]
  rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; exact ⟨hn, .inl hem⟩
  · rw [ha, hb]; exact ⟨Ne.symm hn, .inr hem⟩

private theorem joins_length {i : Inst} (h : Simple i) {u v : Fin i.1} {e : ℕ × ℕ × ℕ}
    (he : e ∈ i.2.1) (hj : Joins u v e) : edgeLength i s(u, v) = e.2.2 := by
  have hem : (e.1, e.2.1) ∈ endpoints i := List.mem_map.mpr ⟨e, he, rfl⟩
  have heq : s(u, v).map Fin.val = s(e.1, e.2.1) := Sym2.eq_iff.mpr hj
  unfold edgeLength
  rw [heq]
  cases hf : i.2.1.find? (fun f => decide (s(e.1, e.2.1) = s(f.1, f.2.1))) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf e he)
  | some f =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq' := List.find?_some hf
    simp only [decide_eq_true_eq, Sym2.eq_iff] at heq'
    rcases heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ h.1)).mp h.1
      have : e = f := hinj e he f hmem (Prod.ext ha hb)
      subst f
      rfl
    · exact ((h.2 _ hem).2.2.2 (by rw [ha, hb]; exact List.mem_map.mpr ⟨f, hmem, rfl⟩)).elim

private theorem tree_sound {i : Inst} {ds : List ℕ} (h : TreeCheck i ds) : WellFormed i := by
  obtain ⟨hs, hl, hw, hr⟩ := h
  rw [hw] at hr
  let root : Fin i.1 := ⟨0, by omega⟩
  have hreach (u : Fin i.1) : (Graph i).Reachable root u := by
    induction u using WellFounded.induction (measure (fun v : Fin i.1 => ds.getD v 0)).wf with
    | h u ih =>
      rcases hr u (List.mem_range.mpr u.isLt) with h₀ | ⟨v, hvm, hd, e, hem, hj⟩
      · rw [show u = root from Fin.ext h₀]
      let w : Fin i.1 := ⟨v, List.mem_range.mp hvm⟩
      exact (ih w hd).trans (joins_adj (u := u) (v := w) hs hem hj).symm.reachable
  refine ⟨(simple_iff i).mp hs, hw, isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
  · have : Nonempty (Fin i.1) := ⟨root⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · rw [edge_count hs, Nat.card_fin]
    exact hl

private theorem tree_complete {i : Inst} (h : WellFormed i) :
    ∃ ds, TreeCheck i ds ∧ (bitEncode ds).length ≤ i.1 * (2 * i.1 + 1) := by
  classical
  have hs := (simple_iff i).mpr h.1
  have ht := h.2.2.connected
  have he := (isTree_iff_connected_and_card.mp h.2.2).2
  rw [edge_count hs, Nat.card_fin] at he
  let root : Fin i.1 := ⟨0, by omega⟩
  let ds := List.ofFn ((Graph i).dist root)
  have hd (v : Fin i.1) : ds.getD v 0 = (Graph i).dist root v := by
    rw [List.getD_eq_getElem _ _ (by simp [ds])]
    simp [ds]
  refine ⟨ds, ⟨hs, he, h.2.1, ?_⟩, ?_⟩
  · rw [h.2.1]
    intro u hu
    refine or_iff_not_imp_left.mpr fun hne => ?_
    let w : Fin i.1 := ⟨u, List.mem_range.mp hu⟩
    obtain ⟨v, ha, hvd⟩ := SimpleGraph.exists_parent ht (show w ≠ root from
      fun e => hne (congrArg Fin.val e))
    refine ⟨v, List.mem_range.mpr v.isLt, ?_, adj_joins ha⟩
    change ds.getD v 0 < ds.getD w 0
    rw [hd, hd, ← hvd]
    omega
  · apply bounded_nat_list_encode_length_le _ _ (by simp [ds])
    intro d hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    obtain ⟨p, hp, hl⟩ := ht.exists_path_of_dist root v
    simpa [hl] using hp.length_lt

/-! ### Soundness of the routes -/

private abbrev Demand (i : Inst) := {v : Fin i.1 // 0 < weight i v}

private def load {i : Inst} (S : Finset (Demand i)) : ℕ := ∑ v ∈ S, weight i v.1

private def travel {i : Inst} {u v : Fin i.1} (w : (Graph i).Walk u v) : ℕ :=
  i.2.2.2.2.2.1 * (w.edges.map (edgeLength i)).sum

private theorem marked_cons {q : Stop} {l : List Stop} {u : ℕ} :
    Marked (q :: l) u ↔ (q.1 = u ∧ q.2.2.2.1 = 1) ∨ Marked l u := by simp [Marked]

private theorem load_bound {i : Inst} {l : List Stop} {p : Stop}
    (h : Span (Step i) p l (blank 0 0 0)) (S : Finset (Demand i))
    (hs : ∀ v ∈ S, Marked l v.1) : load S ≤ p.2.1 := by
  induction l generalizing p S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      simpa [Marked] using hs v hv
    simp [this, load]
  | cons q l ih =>
    obtain ⟨⟨-, -, hw⟩, ht⟩ := span_cons.mp h
    by_cases hm : ∃ v ∈ S, q.1 = v.1.val ∧ q.2.2.2.1 = 1
    · obtain ⟨v, hv, he, hf⟩ := hm
      have hrest : load (S.erase v) ≤ q.2.1 := by
        apply ih ht
        intro w hw
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
        exact (marked_cons.mp (hs w hmem)).resolve_left fun h =>
          hne (Subtype.ext (Fin.ext (h.1.symm.trans he)))
      have hl : load (S.erase v) + weight i v.1 = load S := Finset.sum_erase_add _ _ hv
      rcases hw with ⟨h₀, -⟩ | ⟨-, h₁⟩
      · omega
      rw [he] at h₁
      change q.2.1 + weight i v.1 = p.2.1 at h₁
      omega
    · have hrest := ih ht S fun v hv => (marked_cons.mp (hs v hv)).resolve_left
        fun h => hm ⟨v, hv, h⟩
      rcases hw with ⟨-, he⟩ | ⟨-, he⟩ <;> omega

private theorem step_sound {i : Inst} (hs : Simple i) {p q : Stop} {u : Fin i.1}
    (hu : p.1 = u.val) (h : Step i p q) :
    ∃ v : Fin i.1, q.1 = v.val ∧ ∃ w : (Graph i).Walk u v,
      travel w + q.2.2.1 = p.2.2.1 := by
  obtain ⟨hmove, hb, -⟩ := h
  rcases hmove with ⟨he, hz⟩ | ⟨e, he, hj, hc⟩
  · exact ⟨u, he.symm.trans hu, .nil, by simpa [travel, hz] using hb⟩
  have hv : q.1 < i.1 := by
    obtain ⟨h₁, h₂, -⟩ := ((simple_iff i).mp hs).2 e he
    rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  let v : Fin i.1 := ⟨q.1, hv⟩
  have hj' : Joins u v e := hu ▸ hj
  refine ⟨v, rfl, .cons (joins_adj hs he hj') .nil, ?_⟩
  simp [travel, joins_length hs he hj', hc, add_comm, hb]

private theorem walk_sound {i : Inst} (hs : Simple i) {r : Fin i.1} (hr : r.val = 0)
    {l : List Stop} {p : Stop} {u : Fin i.1} (hu : p.1 = u.val)
    (h : Span (Step i) p l (blank 0 0 0)) :
    ∃ w : (Graph i).Walk u r, travel w = p.2.2.1 ∧
      ∀ v : Fin i.1, Marked l v → v ∈ w.support := by
  induction l generalizing p u with
  | nil =>
    obtain ⟨v, hv, w, hw⟩ := step_sound hs hu (span_nil.mp h)
    have : v = r := Fin.ext (hv.symm.trans hr.symm)
    subst v
    exact ⟨w, by simpa [blank] using hw, by simp [Marked]⟩
  | cons q l ih =>
    obtain ⟨hs', ht⟩ := span_cons.mp h
    obtain ⟨v, hv, w, hw⟩ := step_sound hs hu hs'
    obtain ⟨w', hw', hmem⟩ := ih hv ht
    refine ⟨w.append w', ?_, fun x hx => ?_⟩
    · simpa [travel, Walk.edges_append, mul_add, ← hw'] using
        (show travel w + travel w' = p.2.2.1 by rw [hw', hw])
    · rw [Walk.mem_support_append_iff]
      rcases marked_cons.mp hx with ⟨he, -⟩ | hx
      · rw [show x = v from Fin.ext (he.symm.trans hv)]
        exact .inl w.end_mem_support
      · exact .inr (hmem x hx)

private def charge (r : Route) : ℕ := r.2.2.2.2.1

private theorem fleet_budget {i : Inst} {rs : List Route} {p : Route}
    (h : Span Link p rs (depot 0)) (hok : ∀ r ∈ rs, RouteOk i r) :
    i.2.2.2.2.1 * rs.length + (rs.map charge).sum = p.2.2.1 := by
  induction rs generalizing p with
  | nil => simpa [Link, depot] using (span_nil.mp h).symm
  | cons r rs ih =>
    obtain ⟨h₁, h₂, -⟩ := hok r (by simp)
    obtain ⟨hl, ht⟩ := span_cons.mp h
    have ih' := ih ht fun s hs => hok s (by simp [hs])
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, charge]
    unfold Link at hl
    omega

private theorem sound {i : Inst} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ CapacitatedVehicleRoutingTreesFeasible i := by
  classical
  have ht := tree_sound h.1
  obtain ⟨hb, hl, hok, hcov⟩ := h.2
  let rs := c.2.2
  rw [ht.2.1] at hcov
  let r : Fin i.1 := ⟨0, by have := h.1.2.1; omega⟩
  have hw (k : Fin rs.length) : ∃ w : (Graph i).Walk r r, travel w = charge (rs.get k) ∧
      ∀ v : Fin i.1, Picks (rs.get k) v → v ∈ w.support :=
    walk_sound ((simple_iff i).mpr ht.1) rfl rfl (hok _ (rs.get_mem k)).2.2.2
  choose C hC hv using hw
  have ha (v : Demand i) : ∃ k : Fin rs.length, Picks (rs.get k) v.1 := by
    obtain ⟨a, ha, hp⟩ := (hcov _ (List.mem_range.mpr v.1.isLt)).resolve_left (Nat.ne_of_gt v.2)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨k, hp⟩
  choose s hs using ha
  refine ⟨ht, r, rfl, rs.length, C, s, fun v => hv _ _ (hs v), fun k => ?_, ?_⟩
  · obtain ⟨-, -, hQ, hst⟩ := hok _ (rs.get_mem k)
    refine le_trans (load_bound hst _ ?_) (le_of_not_gt hQ)
    intro v hvm
    rw [← (Finset.mem_filter.mp hvm).2]
    exact hs v
  · have hc : i.2.2.2.2.2.1 * ∑ k, ((C k).edges.map (edgeLength i)).sum =
        (rs.map charge).sum := by
      rw [Finset.mul_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
      exact Finset.sum_congr rfl fun k _ => hC k
    rw [hc, fleet_budget hl hok]
    exact le_of_not_gt hb

/-! ### Short walks

The objective need not bound the number of edges traversed. Split at the first visit to a
required vertex and shortcut just this prefix. Induction on the remaining required vertices
keeps every required visit, without assuming any edge has positive length.
-/

private theorem shorten {i : Inst} {u r : Fin i.1} (w : (Graph i).Walk u r)
    (S : Finset (Fin i.1)) (hs : ∀ v ∈ S, v ∈ w.support) :
    ∃ p : (Graph i).Walk u r, travel p ≤ travel w ∧ p.length ≤ (S.card + 1) * i.1 ∧
      ∀ v ∈ S, v ∈ p.support := by
  have hb {x y : Fin i.1} (q : (Graph i).Walk x y) :
      travel q.bypass ≤ travel q ∧ q.bypass.length < i.1 := by
    refine ⟨Nat.mul_le_mul_left _ ((q.edges_bypass_sublist_edges.map _).sum_le_sum
      (fun _ _ => Nat.zero_le _)), ?_⟩
    simpa using q.bypass_isPath.length_lt
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨w.bypass, (hb w).1, by simpa using (hb w).2.le, by simp⟩
    obtain ⟨v, hv, hm, hfirst⟩ := Walk.exists_mem_support_forall_mem_support_imp_eq
      (p := w) S ⟨a, Finset.mem_filter.mpr ⟨ha, hs a ha⟩⟩
    let q := w.takeUntil v hm
    let t := w.dropUntil v hm
    have he : q.append t = w := w.take_spec hm
    have hrest : ∀ x ∈ S.erase v, x ∈ t.support := by
      intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      have hxw : x ∈ (q.append t).support := he.symm ▸ hs x hmem
      exact (Walk.mem_support_append_iff _ _).mp hxw |>.resolve_left
        fun h => hne (hfirst x hmem h)
    obtain ⟨p, hp, hl, hc⟩ := ih _ (Finset.erase_ssubset hv) t hrest
    refine ⟨q.bypass.append p, ?_, ?_, fun x hx => ?_⟩
    · calc
        _ = travel q.bypass + travel p := by simp [travel, mul_add]
        _ ≤ travel q + travel t := Nat.add_le_add (hb q).1 hp
        _ = travel (q.append t) := by simp [travel, mul_add]
        _ = travel w := congrArg travel he
    · rw [Walk.length_append, Nat.succ_mul, Nat.add_comm]
      rw [Finset.card_erase_add_one hv] at hl
      exact Nat.add_le_add hl (hb q).2.le
    · rw [Walk.mem_support_append_iff]
      by_cases hxv : x = v
      · exact .inl (hxv.symm ▸ q.bypass.end_mem_support)
      · exact .inr (hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩))

/-! ### Recording a walk

In the walk recorded by `record_walk`, each pickup is a stationary step. A move records its
charge rather than the edge length: the charge is at most the travel budget before the move,
even when the distance coefficient is zero.
-/

private def stopBound {R : Type} [Semiring R] (M : R) : R := 9 * M + 4

private theorem stop_size {M u q b f a : ℕ} (hu : u < M) (hq : q.size ≤ M)
    (hb : b.size ≤ M) (hf : f ≤ 1) (ha : a.size ≤ M) :
    (bitEncode ((u, q, b, f, a) : Stop)).length ≤ stopBound M := by
  have h₁ : u.size ≤ M := Nat.size_le.mpr (hu.trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le_size hf
  rw [Nat.size_one] at h₂
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, stopBound]
  omega

private def Recorded (i : Inst) (M : ℕ) (u : Fin i.1) (S : Finset (Demand i)) (b n : ℕ) : Prop :=
  ∃ l : List Stop, Span (Step i) (blank u (load S) b) l (blank 0 0 0) ∧
    (∀ v ∈ S, Marked l v.1) ∧ l.length ≤ n ∧ ∀ q ∈ l, (bitEncode q).length ≤ stopBound M

private theorem prepend {i : Inst} {p q : Stop} {l : List Stop} (h : Step i p q)
    (ht : Span (Step i) (blank q.1 q.2.1 q.2.2.1) l (blank 0 0 0)) :
    Span (Step i) p (q :: l) (blank 0 0 0) := by
  refine span_cons.mpr ⟨h, ?_⟩
  cases l with
  | nil => rw [span_nil] at ht ⊢; exact ht
  | cons _ _ => rw [span_cons] at ht ⊢; exact ht

private theorem pickup {i : Inst} {M b n : ℕ} (hn : i.1 ≤ M) (hb : b.size ≤ M)
    {u : Fin i.1} {S : Finset (Demand i)} (hq : (load S).size ≤ M)
    (h : ∀ T ⊆ S, (∀ v ∈ T, v.1 ≠ u) → Recorded i M u T b n) :
    Recorded i M u S b (n + 1) := by
  by_cases he : ∃ v ∈ S, v.1 = u
  · obtain ⟨v, hv, rfl⟩ := he
    obtain ⟨l, hl, hm, hlen, hs⟩ := h (S.erase v) (Finset.erase_subset _ _)
      fun x hx heq => (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
    have he : load (S.erase v) + weight i v.1 = load S := Finset.sum_erase_add _ _ hv
    let q : Stop := (v.1.val, load (S.erase v), b, 1, 0)
    refine ⟨q :: l, prepend ⟨.inl ⟨rfl, rfl⟩, rfl, .inr ⟨rfl, he⟩⟩ hl,
      fun x hx => ?_, Nat.succ_le_succ hlen, ?_⟩
    · by_cases hxv : x = v
      · subst x; exact marked_cons.mpr (.inl ⟨rfl, rfl⟩)
      exact marked_cons.mpr (.inr (hm _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)))
    · rw [List.forall_mem_cons]
      exact ⟨stop_size (v.1.isLt.trans_le hn) ((Nat.size_le_size (by omega)).trans hq)
        hb le_rfl (by simp), hs⟩
  · obtain ⟨l, hl, hm, hlen, hs⟩ := h S (Finset.Subset.refl _)
      fun x hx hxu => he ⟨x, hx, hxu⟩
    exact ⟨l, hl, hm, hlen.trans (Nat.le_succ _), hs⟩

private theorem record_walk {i : Inst} (hs : Simple i) {M : ℕ} (hn : i.1 ≤ M)
    {u r : Fin i.1} (hr : r.val = 0)
    (w : (Graph i).Walk u r) (S : Finset (Demand i)) (hv : ∀ v ∈ S, v.1 ∈ w.support)
    (hq : (load S).size ≤ M) (hb : (travel w).size ≤ M) :
    Recorded i M u S (travel w) (2 * w.length + 1) := by
  induction w generalizing S with
  | nil =>
    apply pickup hn hb hq
    intro T ht hne
    have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hne x hx (by simpa using hv _ (ht hx))
    subst T
    exact ⟨[], span_nil.mpr (by simp [Step, blank, travel, load, hr]), by simp⟩
  | @cons u v r ha w ih =>
    apply pickup hn hb hq
    intro T ht hne
    have hv' : ∀ x ∈ T, x.1 ∈ w.support := by
      intro x hx
      exact (List.mem_cons.mp (hv x (ht hx))).resolve_left (hne x hx)
    have hq' : (load T).size ≤ M :=
      (Nat.size_le_size (Finset.sum_le_sum_of_subset_of_nonneg ht
        (fun _ _ _ => Nat.zero_le _))).trans hq
    obtain ⟨e, hem, hj⟩ := adj_joins ha
    let a := i.2.2.2.2.2.1 * e.2.2
    have hcost : travel w + a = travel (Walk.cons ha w) := by
      simp [travel, a, joins_length hs hem hj, mul_add, add_comm]
    have ha' : a.size ≤ M := (Nat.size_le_size (by omega)).trans hb
    have hb' : (travel w).size ≤ M := (Nat.size_le_size (by omega)).trans hb
    obtain ⟨l, hl, hm, hlen, hsmall⟩ := ih hr T hv' hq' hb'
    let q : Stop := (v.val, load T, travel w, 0, a)
    refine ⟨q :: l, prepend ⟨.inr ⟨e, hem, hj, rfl⟩, hcost, .inl ⟨rfl, rfl⟩⟩ hl,
      fun x hx => marked_cons.mpr (.inr (hm x hx)), ?_, ?_⟩
    · simp only [List.length_cons, Walk.length_cons]; omega
    · exact List.forall_mem_cons.mpr
        ⟨stop_size (v.isLt.trans_le hn) hq' hb' (by decide) ha', hsmall⟩

/-! ### Bounding the certificate constructed for a yes-instance -/

private def routeBound {R : Type} [Semiring R] (M : R) : R :=
  10 * M + 5 + (2 * ((M + 1) * M) + 1) * (2 * stopBound M + 1)

private def certBound {R : Type} [Semiring R] (M : R) : R :=
  2 * (M * (2 * M + 1)) + 2 * M + 2 + M * (2 * routeBound M + 1)

private theorem route_size {a b c q d M : ℕ} {l : List Stop} (ha : a.size ≤ M)
    (hb : b.size ≤ M) (hc : c.size ≤ M) (hq : q.size ≤ M) (hd : d.size ≤ M)
    (hl : l.length ≤ 2 * ((M + 1) * M) + 1) (hs : ∀ p ∈ l, (bitEncode p).length ≤ stopBound M) :
    (bitEncode ((a, b, c, q, d, l) : Route)).length ≤ routeBound M := by
  have h := (PolyRaw.length_encode_list_le l _ hs).trans (Nat.mul_le_mul_right _ hl)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, routeBound]
  omega

private theorem record_fleet {i : Inst} (hs : Simple i) {M : ℕ} (hn : i.1 ≤ M)
    (hQ : i.2.2.2.1.size ≤ M) (hB : i.2.2.2.2.2.2.size ≤ M)
    {r : Fin i.1} (hr : r.val = 0) {m : ℕ} (C : Fin m → (Graph i).Walk r r)
    (s : Demand i → Fin m) (hv : ∀ v, v.1 ∈ (C (s v)).support)
    (hq : ∀ k, load (Finset.univ.filter (fun v => s v = k)) ≤ i.2.2.2.1)
    (U : Finset (Fin m)) (hb : ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ≤ i.2.2.2.2.2.2) :
    ∃ (b : ℕ) (rs : List Route), b ≤ ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ∧
      Span Link (depot b) rs (depot 0) ∧ (∀ a ∈ rs, RouteOk i a) ∧
      (∀ v : Demand i, s v ∈ U → ∃ a ∈ rs, Picks a v.1) ∧ rs.length = U.card ∧
      ∀ a ∈ rs, (bitEncode a).length ≤ routeBound M := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0, [], by simp [span_nil, Link, depot]⟩
  | @insert k U hk ih =>
    rw [Finset.sum_insert hk] at hb
    obtain ⟨b, rs, hcost, hlink, hok, hcov, hlen, hsize⟩ := ih (by omega)
    let S := Finset.univ.filter fun v => s v = k
    let T := (C k).support.toFinset
    obtain ⟨p, hp, hpl, hpv⟩ := shorten (C k) T (by simp [T])
    have hT : T.card ≤ M := (show T.card ≤ i.1 by simpa using T.card_le_univ).trans hn
    have hpl' := hpl.trans (Nat.mul_le_mul (Nat.succ_le_succ hT) hn)
    have hv' : ∀ v ∈ S, v.1 ∈ p.support := by
      intro v h
      refine hpv _ (List.mem_toFinset.mpr ?_)
      rw [← (Finset.mem_filter.mp h).2]
      exact hv v
    have hq' : (load S).size ≤ M := (Nat.size_le_size (hq k)).trans hQ
    have size (n : ℕ) (h : n ≤ i.2.2.2.2.2.2) : n.size ≤ M := (Nat.size_le_size h).trans hB
    have hd := size (travel p) (by omega)
    obtain ⟨l, hl, hlv, hll, hls⟩ := record_walk hs hn hr p S hv' hq' hd
    let a : Route := (b + travel p + i.2.2.2.2.1, b + travel p, b, load S, travel p, l)
    have ha : RouteOk i a := ⟨rfl, rfl, not_lt.mpr (hq k), by simpa [hr] using hl⟩
    have ha' : (bitEncode a).length ≤ routeBound M :=
      route_size (size _ (by omega)) (size _ (by omega)) (size _ (by omega)) hq' hd
        (hll.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hpl'))) hls
    refine ⟨a.1, a :: rs, ?_, span_cons.mpr ⟨rfl, ?_⟩, List.forall_mem_cons.mpr ⟨ha, hok⟩,
      ?_, by simp [hlen, hk], List.forall_mem_cons.mpr ⟨ha', hsize⟩⟩
    · rw [Finset.sum_insert hk]
      dsimp only [a]
      omega
    · cases rs with
      | nil => rw [span_nil] at hlink ⊢; exact hlink
      | cons _ _ => rw [span_cons] at hlink ⊢; exact hlink
    · intro v h
      rcases Finset.mem_insert.mp h with he | he
      · exact ⟨a, List.mem_cons_self, hlv v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
      obtain ⟨a', hm, hc⟩ := hcov v he
      exact ⟨a', List.mem_cons_of_mem _ hm, hc⟩

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : CapacitatedVehicleRoutingTreesFeasible i) :
    ∃ c : Cert, Accept i c ∧ (bitEncode c).length ≤ certBound (bitEncode i).length := by
  classical
  let M := (bitEncode i).length
  have hsmall : i.1 ≤ M ∧ i.2.2.2.1.size ≤ M ∧ i.2.2.2.2.2.2.size ≤ M := by
    have hn := PolyRaw.length_le_encode_list i.2.2.1
    rw [hw.2.1] at hn
    simp only [M, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  obtain ⟨hn, hq, hB⟩ := hsmall
  obtain ⟨ds, ht, hds⟩ := tree_complete hw
  obtain ⟨r, hr, m, C, s, hvisit, hQ, hbudget⟩ := hf
  -- Drop all unused vehicles before writing the certificate.
  let U := Finset.univ.image s
  have hu : U.card ≤ i.1 := Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    simpa using Fintype.card_subtype_le (fun v : Fin i.1 => 0 < weight i v))
  have hb : ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ≤ i.2.2.2.2.2.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ => Nat.zero_le _)) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
    simpa only [travel, ← Finset.mul_sum] using hbudget
  obtain ⟨b, rs, hcost, hl, hok, hcov, hlen, hsize⟩ :=
    record_fleet ((simple_iff i).mpr hw.1) hn hq hB hr C s hvisit hQ U hb
  refine ⟨(ds, b, rs), ⟨ht, not_lt.mpr (hcost.trans hb), hl, hok, ?_⟩, ?_⟩
  · rw [hw.2.1]
    intro v hm
    have hvn : v < i.1 := List.mem_range.mp hm
    by_cases h : i.2.2.1.getD v 0 = 0
    · exact .inl h
    let u : Demand i := ⟨⟨v, hvn⟩, Nat.pos_of_ne_zero h⟩
    exact .inr (hcov u (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  · have hbs := (Nat.size_le_size (hcost.trans hb)).trans hB
    have hrl : rs.length ≤ M := hlen.le.trans (hu.trans hn)
    have hrl' := (PolyRaw.length_encode_list_le rs _ hsize).trans (Nat.mul_le_mul_right _ hrl)
    have hds' := hds.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1))
    change (bitEncode ((ds, b, rs) : Cert)).length ≤ certBound M
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, certBound]
    omega

/-- **CAPACITATED VEHICLE ROUTING ON TREES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem capacitatedVehicleRoutingTrees_mem_NP :
    capacitatedVehicleRoutingTreesDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyCanonical Inst := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hi' : PolyDecodable Inst := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyCanonical Cert := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hc' : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_polyRaw hi hi' hc hc'
    (P := fun i => WellFormed i ∧ CapacitatedVehicleRoutingTreesFeasible i) ?_ polyAccept
    (fun _ _ h => sound (of_decide_eq_true h)) (certBound Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [capacitatedVehicleRoutingTreesDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, h, hl⟩ := complete hw hf
    exact ⟨c, decide_eq_true h, by simpa [certBound, routeBound, stopBound] using hl⟩

end MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
