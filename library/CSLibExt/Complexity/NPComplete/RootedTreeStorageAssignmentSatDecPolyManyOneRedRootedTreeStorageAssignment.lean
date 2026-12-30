/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RootedTreeStorageAssignmentDefs
import MathlibExt.GameTheory.ExplorerDirectorPath
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to ROOTED TREE STORAGE ASSIGNMENT

The theorem `satDec_polyManyOneRed_rootedTreeStorageAssignment` reduces SAT through
3-colorability. A request containing all vertices forces the rooted tree to be a path.
The minimum cost of a two-element request is the number of intervening vertices. The
construction uses padding and complementary pairs to turn a cut bound into the storage budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

open SimpleGraph

private theorem depths_along_walk {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r : V) {u v : V} (p : G.Walk u v) (h : G.dist r v = G.dist r u + p.length) :
    p.support.map (G.dist r) = List.range' (G.dist r u) (p.length + 1) := by
  induction p with
  | nil => simp
  | @cons u w v huw q ih =>
    have h₁ := hG.dist_triangle (u := r) (v := u) (w := w)
    rw [dist_eq_one_iff_adj.mpr huw] at h₁
    have h₂ := (hG.dist_triangle (u := r) (v := w) (w := v)).trans
      (Nat.add_le_add_left (SimpleGraph.dist_le q) (G.dist r w))
    simp only [Walk.length_cons] at h
    have hw : G.dist r w = G.dist r u + 1 := by omega
    have hv : G.dist r v = G.dist r w + q.length := by omega
    simp only [Walk.support_cons, List.map_cons, Walk.length_cons, List.range'_succ, ih hv, hw]

private theorem depth_mem {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r : V) {u v x : V} (p : G.Walk u v) (h : G.dist r v = G.dist r u + p.length)
    (hx : x ∈ p.support) :
    G.dist r u ≤ G.dist r x ∧ G.dist r x ≤ G.dist r u + p.length := by
  have hg : G.dist r x ∈ p.support.map (G.dist r) := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [depths_along_walk hG r p h, List.mem_range'_1] at hg
  omega

private theorem card_path_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private theorem depth_equiv {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (r : Fin n) {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath)
    (hd : G.dist r v = G.dist r u + p.length) (hall : ∀ x, x ∈ p.support) :
    ∃ f : Fin n ≃ Fin n, ∀ x, (f x).val = G.dist r x := by
  have hu : G.dist r u = 0 := by
    have hh := (depth_mem hG r p hd (hall r)).1
    simpa using hh
  have hn : p.length + 1 = n := by
    have hfull : p.support.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hall x)
    rw [← card_path_support hp, hfull, Finset.card_fin]
  have hb (x : Fin n) : G.dist r x < n := by
    have hh := (depth_mem hG r p hd (hall x)).2
    omega
  let f (x : Fin n) : Fin n := ⟨G.dist r x, hb x⟩
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp (hall x)
    obtain ⟨b, rfl⟩ := List.mem_iff_get.mp (hall y)
    have hm : (p.support.map (G.dist r)).Nodup := by
      rw [depths_along_walk hG r p hd]
      exact List.nodup_range'
    have eq : (p.support.map (G.dist r)).get ⟨a.val, by simpa using a.isLt⟩ =
        (p.support.map (G.dist r)).get ⟨b.val, by simpa using b.isLt⟩ := by
      simpa using congrArg Fin.val he
    have hb := hm.injective_get eq
    exact congrArg p.support.get
      (Fin.ext (congrArg (fun j : Fin (p.support.map (G.dist r)).length => j.val) hb))
  exact ⟨Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩, fun _ => rfl⟩

private def pairRequest {n : ℕ} (e : Fin n × Fin n) : List ℕ := [e.1.val, e.2.val]

private def gap {n : ℕ} (f : Fin n ≃ Fin n) (e : Fin n × Fin n) : ℕ :=
  Nat.dist (f e.1).val (f e.2).val - 1

private abbrev storageInstance {n : ℕ} (es : List (Fin n × Fin n)) (K : ℕ) :
    RootedTreeStorageAssignmentInstance :=
  (n, List.range n :: es.map pairRequest, K)

private theorem pair_cost {n : ℕ} {e : Fin n × Fin n}
    (he : e.1 ≠ e.2) (s : Finset (Fin n)) (ha : e.1 ∈ s) (hb : e.2 ∈ s) :
    (s.filter fun x => x.val ∉ pairRequest e).card + 2 = s.card := by
  have hh : (s.filter fun x => x.val ∈ pairRequest e) = {e.1, e.2} := by
    ext x
    simp only [Finset.mem_filter, pairRequest, List.mem_cons, List.not_mem_nil, or_false,
      Fin.val_inj, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb), h⟩⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := s)
    (fun x : Fin n => x.val ∈ pairRequest e)
  rw [hh, Finset.card_pair he] at hcard
  omega

private theorem sum_getElem {α : Type*} (l : List α) (v : α → ℕ) :
    (∑ j : Fin l.length, v l[j]) = (l.map v).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l v)

private theorem full_and_pairs_sound {n K : ℕ} (es : List (Fin n × Fin n))
    (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (h : RootedTreeStorageAssignmentFeasible (storageInstance es K)) :
    ∃ f : Fin n ≃ Fin n, (es.map (gap f)).sum ≤ K := by
  obtain ⟨S, hS, hcost, T, hT, r, hp⟩ := h
  obtain ⟨u, v, p, hpath, hsupp, hdir⟩ := hp 0
  have hall (x : Fin n) : x ∈ p.support := by
    apply List.mem_toFinset.mp
    rw [hsupp]
    exact hS 0 x (List.mem_range.mpr x.isLt)
  obtain ⟨f, hf⟩ := depth_equiv hT.connected r p hpath hdir hall
  refine ⟨f, ?_⟩
  let cost (j : Fin (es.map pairRequest).length) :=
    ((S j.succ).filter fun x : Fin n => x.val ∉ (es.map pairRequest)[j]).card
  have htail : (∑ j, cost j) ≤ K := by
    change (∑ j : Fin ((es.map pairRequest).length + 1),
      ((S j).filter fun x : Fin n => x.val ∉ (List.range n :: es.map pairRequest)[j]).card) ≤ K
      at hcost
    rw [Fin.sum_univ_succ] at hcost
    exact (Nat.le_add_left _ _).trans hcost
  let idx : Fin es.length ≃ Fin (es.map pairRequest).length := finCongr (by simp)
  have hpoint (j : Fin es.length) : gap f es[j] ≤ cost (idx j) := by
    let e := es[j]
    let k := idx j
    have hk : (es.map pairRequest)[k] = pairRequest e := by
      simp [k, e, idx]
    have hreq : (List.range n :: es.map pairRequest)[k.succ] = pairRequest e := hk
    have ha : e.1 ∈ S k.succ := hS k.succ e.1 (by rw [hreq]; simp [pairRequest])
    have hb : e.2 ∈ S k.succ := hS k.succ e.2 (by rw [hreq]; simp [pairRequest])
    obtain ⟨a, b, q, hq, hqs, hqd⟩ := hp k.succ
    have h₁ := depth_mem hT.connected r q hqd (List.mem_toFinset.mp (hqs.symm ▸ ha))
    have h₂ := depth_mem hT.connected r q hqd (List.mem_toFinset.mp (hqs.symm ▸ hb))
    have hc := pair_cost (hne e (List.getElem_mem _)) _ ha hb
    have hc' : (S k.succ).card = q.length + 1 := hqs ▸ card_path_support hq
    rw [hc'] at hc
    change gap f e ≤ cost k
    simp only [cost, hk, gap, hf, Nat.dist]
    omega
  calc
    _ = ∑ j : Fin es.length, gap f es[j] := (sum_getElem es (gap f)).symm
    _ ≤ ∑ j : Fin es.length, cost (idx j) := Finset.sum_le_sum fun j _ => hpoint j
    _ ≤ K := (Equiv.sum_comp idx cost).trans_le htail

private theorem full_and_pairs_complete {n K : ℕ} (hn : 0 < n) (es : List (Fin n × Fin n))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) (f : Fin n ≃ Fin n) (h : (es.map (gap f)).sum ≤ K) :
    RootedTreeStorageAssignmentFeasible (storageInstance es K) := by
  classical
  let zero : Fin n := ⟨0, hn⟩
  let P := pathGraph n
  let T := P.comap f
  let iso := Iso.comap f P
  have hT : T.IsTree := iso.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
  let r := f.symm zero
  have hd (a b : Fin n) : T.dist a b = Nat.dist (f a).val (f b).val := by
    rw [← iso.dist_eq]
    exact MathlibExt.GameTheory.ExplorerDirectorPath.path_distance _ _
  have hr (a : Fin n) : T.dist r a = (f a).val := by
    simp [hd, r, zero, Nat.dist]
  have interval (a b : Fin n) (hab : f a ≤ f b) :
      ∃ p : T.Walk a b, p.IsPath ∧ T.dist r b = T.dist r a + p.length ∧
        p.length = (f b).val - (f a).val := by
    obtain ⟨p, hlen⟩ := hT.connected.exists_walk_length_eq_dist a b
    refine ⟨p, p.isPath_of_length_eq_dist hlen, ?_, ?_⟩
    · rw [hr, hr, hlen, hd, Nat.dist_eq_sub_of_le hab]
      omega
    · rw [hlen, hd, Nat.dist_eq_sub_of_le hab]
  have all : ∃ a b : Fin n, ∃ p : T.Walk a b,
      p.IsPath ∧ (∀ x, x ∈ p.support) ∧ T.dist r b = T.dist r a + p.length := by
    let top := f.symm ⟨n - 1, by omega⟩
    have ht : (f top).val = n - 1 := by simp [top]
    have hz : (f r).val = 0 := by simp [r, zero]
    obtain ⟨p, hp, hpdir, hlen⟩ := interval r top (by change (f r).val ≤ _; omega)
    refine ⟨r, top, p, hp, ?_, hpdir⟩
    have hc : p.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_path_support hp, hlen, ht, hz, Fintype.card_fin]
      omega
    intro x
    exact List.mem_toFinset.mp (hc ▸ Finset.mem_univ x)
  have pairs (e : Fin n × Fin n) :
      ∃ a b : Fin n, ∃ p : T.Walk a b,
        p.IsPath ∧ e.1 ∈ p.support ∧ e.2 ∈ p.support ∧
        T.dist r b = T.dist r a + p.length ∧ p.length = Nat.dist (f e.1).val (f e.2).val := by
    rcases le_total (f e.1) (f e.2) with h | h
    · obtain ⟨p, hp, hpd, hlen⟩ := interval e.1 e.2 h
      exact ⟨_, _, p, hp, p.start_mem_support, p.end_mem_support, hpd,
        hlen.trans (Nat.dist_eq_sub_of_le h).symm⟩
    · obtain ⟨p, hp, hpd, hlen⟩ := interval e.2 e.1 h
      exact ⟨_, _, p, hp, p.end_mem_support, p.start_mem_support, hpd,
        hlen.trans (by rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h])⟩
  have witness (j : Fin (List.range n :: es.map pairRequest).length) :
      ∃ a b : Fin n, ∃ p : T.Walk a b,
        p.IsPath ∧ (∀ x : Fin n, x.val ∈ (List.range n :: es.map pairRequest)[j] →
          x ∈ p.support) ∧ T.dist r b = T.dist r a + p.length ∧
        (p.support.toFinset.filter
          fun x : Fin n => x.val ∉ (List.range n :: es.map pairRequest)[j]).card =
          (0 :: es.map (gap f))[j.val]'(by simpa using j.isLt) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · obtain ⟨a, b, p, hp, hmem, hdir⟩ := all
      exact ⟨a, b, p, hp, fun x _ => hmem x, hdir, by simp [List.mem_range]⟩
    · have hk : k.val < es.length := by simpa only [List.length_map] using k.isLt
      let e := es[k.val]
      obtain ⟨a, b, p, hp, ha, hb, hdir, hlen⟩ := pairs e
      have qa := List.mem_toFinset.mpr ha
      have qb := List.mem_toFinset.mpr hb
      have hreq : (List.range n :: es.map pairRequest)[k.succ] = pairRequest e := by
        change (es.map pairRequest)[k] = pairRequest e
        simp [e]
      refine ⟨a, b, p, hp, fun x hx => ?_, hdir, ?_⟩
      · rw [hreq] at hx
        simp only [pairRequest, List.mem_cons, List.not_mem_nil, or_false, Fin.val_inj] at hx
        exact hx.elim (fun hh => hh.symm ▸ ha) (fun hh => hh.symm ▸ hb)
      · have hc := pair_cost (hne e (List.getElem_mem _)) _ qa qb
        rw [card_path_support hp, hlen] at hc
        rw [hreq]
        change _ = (es.map (gap f))[k.val]'(by simpa only [List.length_map] using hk)
        rw [List.getElem_map]
        change _ = gap f e
        unfold gap
        omega
  choose a b p hp hcover hroot hcharge using witness
  refine ⟨fun j => (p j).support.toFinset, fun j x hx => List.mem_toFinset.mpr (hcover j x hx),
    ?_, T, hT, r, fun j => ⟨a j, b j, p j, hp j, rfl, hroot j⟩⟩
  let costs := 0 :: es.map (gap f)
  let idx : Fin costs.length ≃ Fin (List.range n :: es.map pairRequest).length :=
    finCongr (by simp [costs])
  let actual (j : Fin (List.range n :: es.map pairRequest).length) :=
    ((p j).support.toFinset.filter
      fun x : Fin n => x.val ∉ (List.range n :: es.map pairRequest)[j]).card
  change (∑ j, actual j) ≤ K
  have hc (j : Fin costs.length) : actual (idx j) = costs[j] := hcharge (idx j)
  rw [← Equiv.sum_comp idx actual]
  simp_rw [hc]
  exact (sum_getElem costs id).trans_le (by simpa [costs] using h)

open Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ

private def colorVertex (v j : ℕ) := 3 * v + j + 1

private def vertexEdges (v : ℕ) : List Edge :=
  let a := colorVertex v 0
  let b := colorVertex v 1
  let c := colorVertex v 2
  [(0, a), (0, b), (0, c), (a, b), (a, c), (b, c)]

private def colorEdges (e : Edge) (j : Fin 3) : List Edge :=
  let a := colorVertex e.1 j.val
  let b := colorVertex e.2 j.val
  [(0, a), (0, b), (a, b)]

private def gadgetEdges (n : ℕ) (es : List Edge) : List Edge :=
  (List.range (n + 1)).flatMap vertexEdges ++
    es.flatMap (fun e => (List.finRange 3).flatMap (colorEdges e))

private def goalCut (n : ℕ) (es : List Edge) : ℕ := 4 * (n + 1) + 6 * es.length

private def crosses (f : ℕ → Bool) (e : Edge) : Bool := f e.1 != f e.2

private theorem count_flatMap {α β : Type*} (l : List α) (g : α → List β) (q : β → Bool) :
    (l.flatMap g).countP q = (l.map (fun x => (g x).countP q)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.countP_append, ih]

private def sameColor (s : ℕ → Bool) (v : ℕ) : Fin 3 :=
  if s (colorVertex v 0) = s 0 then 0 else if s (colorVertex v 1) = s 0 then 1 else 2

private theorem vertex_cut (s : ℕ → Bool) (v : ℕ) :
    (vertexEdges v).countP (crosses s) ≤ 4 ∧
    ((vertexEdges v).countP (crosses s) = 4 →
      ∀ j : Fin 3, s (colorVertex v j.val) = s 0 ↔ j = sameColor s v) := by
  constructor
  · cases h₀ : s 0 <;> cases h₁ : s (colorVertex v 0) <;>
      cases h₂ : s (colorVertex v 1) <;> cases h₃ : s (colorVertex v 2) <;>
        simp [vertexEdges, crosses, h₀, h₁, h₂, h₃]
  · intro h j
    fin_cases j <;> cases h₀ : s 0 <;> cases h₁ : s (colorVertex v 0) <;>
      cases h₂ : s (colorVertex v 1) <;> cases h₃ : s (colorVertex v 2) <;>
        simp [vertexEdges, crosses, sameColor, h₀, h₁, h₂, h₃] at h ⊢

private theorem edge_cut (s : ℕ → Bool) (e : Edge) (j : Fin 3) :
    (colorEdges e j).countP (crosses s) ≤ 2 ∧
    ((colorEdges e j).countP (crosses s) = 2 ↔
      s (colorVertex e.1 j.val) ≠ s 0 ∨ s (colorVertex e.2 j.val) ≠ s 0) := by
  cases h₀ : s 0 <;> cases h₁ : s (colorVertex e.1 j.val) <;>
    cases h₂ : s (colorVertex e.2 j.val) <;> simp [colorEdges, crosses, h₀, h₁, h₂]

private theorem sum_list_cap {α : Type*} (l : List α) (k : ℕ) (f : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ k) :
    (l.map f).sum ≤ l.length * k ∧
    ((l.map f).sum = l.length * k ↔ ∀ a ∈ l, f a = k) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hl, he⟩ := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp, ← he]
    omega

private theorem gadget_cut (n : ℕ) (es : List Edge) (s : ℕ → Bool) :
    (gadgetEdges n es).countP (crosses s) ≤ goalCut n es ∧
    ((gadgetEdges n es).countP (crosses s) = goalCut n es →
      (∀ v ≤ n, (vertexEdges v).countP (crosses s) = 4) ∧
      ∀ e ∈ es, ∀ j : Fin 3, (colorEdges e j).countP (crosses s) = 2) := by
  obtain ⟨hv, hv'⟩ := sum_list_cap (List.range (n + 1)) 4
    (fun v => (vertexEdges v).countP (crosses s)) (fun v _ => (vertex_cut s v).1)
  have hc (e : Edge) := sum_list_cap (List.finRange 3) 2
    (fun j => (colorEdges e j).countP (crosses s)) (fun j _ => (edge_cut s e j).1)
  obtain ⟨he, he'⟩ := sum_list_cap es 6
    (fun e => ((List.finRange 3).flatMap (colorEdges e)).countP (crosses s)) (fun e _ => by
      rw [count_flatMap]
      simpa using (hc e).1)
  rw [List.length_range] at hv hv'
  simp only [gadgetEdges, goalCut, List.countP_append, count_flatMap] at *
  refine ⟨by omega, fun h => ⟨?_, ?_⟩⟩
  · exact fun v hvn => hv'.mp (by omega) v (List.mem_range.mpr (by omega))
  · intro e heMem j
    have ht := he'.mp (by omega) e heMem
    exact (hc e).2.mp (by simpa using ht) j (by simp)

private theorem coloring_from_cut {n : ℕ} {es : List Edge} (s : ℕ → Bool)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : goalCut n es ≤ (gadgetEdges n es).countP (crosses s)) :
    ColProper (sameColor s) es := by
  obtain ⟨hle, hh⟩ := gadget_cut n es s
  obtain ⟨hv, he⟩ := hh (le_antisymm hle h)
  intro e hem heq
  obtain ⟨h₁, h₂⟩ := hb e hem
  let c := sameColor s e.1
  have ha := (vertex_cut s e.1).2 (hv _ h₁.le) c |>.mpr rfl
  have hb' := (vertex_cut s e.2).2 (hv _ h₂.le) c |>.mpr heq
  exact ((edge_cut s e c).2.mp (he e hem c)).elim (fun h => h ha) (fun h => h hb')

private theorem cut_from_coloring {n : ℕ} {es : List Edge} {f : ℕ → Fin 3}
    (hf : ColProper f es) :
    ∃ s : ℕ → Bool, (gadgetEdges n es).countP (crosses s) = goalCut n es := by
  let s (k : ℕ) := decide (k ≠ 0 ∧ (k - 1) % 3 ≠ (f ((k - 1) / 3)).val)
  have hzero : s 0 = false := by simp [s]
  have hcolor (v : ℕ) (j : Fin 3) : s (colorVertex v j.val) = decide (j ≠ f v) := by
    have hm : (3 * v + j.val) % 3 = j.val := by omega
    have hd : (3 * v + j.val) / 3 = v := by omega
    apply Bool.eq_iff_iff.mpr
    have hpos : 3 * v + j.val + 1 ≠ 0 := by omega
    simp only [s, colorVertex, decide_eq_true_eq, Nat.add_sub_cancel, hm, hd, hpos,
      ne_eq, not_false_eq_true, true_and]
    exact not_congr Fin.ext_iff.symm
  have hv (v : ℕ) : (vertexEdges v).countP (crosses s) = 4 := by
    have h₀ := hcolor v 0
    have h₁ := hcolor v 1
    have h₂ := hcolor v 2
    change s (colorVertex v 0) = _ at h₀
    change s (colorVertex v 1) = _ at h₁
    change s (colorVertex v 2) = _ at h₂
    generalize f v = c at h₀ h₁ h₂
    fin_cases c <;> simp [vertexEdges, crosses, hzero, h₀, h₁, h₂]
  have he (e : Edge) (hem : e ∈ es) (j : Fin 3) :
      (colorEdges e j).countP (crosses s) = 2 := by
    apply (edge_cut s e j).2.mpr
    simp only [hcolor, hzero, ne_eq, decide_eq_false_iff_not, not_not]
    by_contra! heq
    exact hf e hem (heq.1.symm.trans heq.2)
  have h₁ := (sum_list_cap (List.range (n + 1)) 4
    (fun v => (vertexEdges v).countP (crosses s)) (fun v _ => (hv v).le)).2.mpr
      (fun v _ => hv v)
  have h₂ (e : Edge) (hem : e ∈ es) :
      ((List.finRange 3).flatMap (colorEdges e)).countP (crosses s) = 6 := by
    rw [count_flatMap]
    simpa using (sum_list_cap (List.finRange 3) 2
      (fun j => (colorEdges e j).countP (crosses s)) (fun j _ => (he e hem j).le)).2.mpr
        (fun j _ => he e hem j)
  have h₃ := (sum_list_cap es 6
    (fun e => ((List.finRange 3).flatMap (colorEdges e)).countP (crosses s))
      (fun e hem => (h₂ e hem).le)).2.mpr h₂
  refine ⟨s, ?_⟩
  simp only [gadgetEdges, goalCut, List.countP_append] at *
  rw [count_flatMap, h₁, count_flatMap, h₃, List.length_range]
  ac_rfl

private abbrev separates {n : ℕ} (f : Fin n ≃ Fin n) (w : Fin n) (e : Fin n × Fin n) : Prop :=
  min (f e.1) (f e.2) < f w ∧ f w < max (f e.1) (f e.2)

private theorem gap_eq_sum {n : ℕ} (f : Fin n ≃ Fin n) (e : Fin n × Fin n) :
    gap f e = ∑ w : Fin n, if separates f w e then 1 else 0 := by
  classical
  have h := Equiv.sum_comp f (fun z =>
    if min (f e.1) (f e.2) < z ∧ z < max (f e.1) (f e.2) then (1 : ℕ) else 0)
  unfold separates
  rw [h, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have he : Finset.univ.filter (fun z => min (f e.1) (f e.2) < z ∧ z < max (f e.1) (f e.2)) =
      Finset.Ioo (min (f e.1) (f e.2)) (max (f e.1) (f e.2)) := by ext; simp
  rw [he, Fin.card_Ioo]
  unfold gap
  rcases le_total (f e.1) (f e.2) with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, Nat.dist_eq_sub_of_le hab]
  · rw [min_eq_right hba, max_eq_left hba, Nat.dist_comm, Nat.dist_eq_sub_of_le hba]

private theorem sum_gap_by_position {n : ℕ} (f : Fin n ≃ Fin n) (es : List (Fin n × Fin n)) :
    (es.map (gap f)).sum = ∑ w : Fin n, es.countP (fun e => decide (separates f w e)) := by
  classical
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, gap_eq_sum f e]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : separates f w e <;> simp [h, Nat.add_comm]

private def finEdge {m n : ℕ} (e : Fin m × Fin m) (h : m ≤ n) : Fin n × Fin n :=
  (e.1.castLE h, e.2.castLE h)

private theorem padding_order {c d : ℕ} (side : Fin c → Bool) :
    ∃ f : Fin (c + d) ≃ Fin (c + d),
      ∀ (w : Fin d) (e : Fin c × Fin c),
        side e.1 ≠ side e.2 → separates f (w.natAdd c) (finEdge e (Nat.le_add_right c d)) := by
  classical
  let p (v : Fin c) := side v = true
  let L := {v // p v}
  let R := {v // ¬ p v}
  let a := Fintype.card L
  let b := Fintype.card R
  have hab : a + b = c := by
    simpa only [a, b, L, R, Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sumCompl p)
  let E : (L ⊕ R) ⊕ Fin d ≃ Fin (a + (d + b)) :=
    (Equiv.sumAssoc L R (Fin d)).trans
      ((Equiv.sumCongr (Fintype.equivFin L)
        ((Equiv.sumComm R (Fin d)).trans
          ((Equiv.sumCongr (Equiv.refl (Fin d)) (Fintype.equivFin R)).trans
            finSumFinEquiv))).trans finSumFinEquiv)
  let fc : Fin (a + (d + b)) ≃ Fin (c + d) := finCongr (by omega)
  let f := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.sumCompl p).symm (Equiv.refl (Fin d))).trans (E.trans fc))
  have position (w : Fin d) :
      (f (w.natAdd c)).val = a + w.val := by simp [f, E, fc, a]
  have left (v : Fin c) (hv : p v) :
      (f (v.castAdd d)).val < a := by
    simp [f, E, fc, hv, a, Equiv.sumCompl_symm_apply_of_pos]
  have right (v : Fin c) (hv : ¬p v) :
      a + d ≤ (f (v.castAdd d)).val := by
    simp [f, E, fc, hv, a, Equiv.sumCompl_symm_apply_of_neg]
  refine ⟨f, fun w e he => ?_⟩
  obtain ⟨u, v⟩ := e
  change side u ≠ side v at he
  have hpos := position w
  have hw := w.isLt
  have casesSide : (p u ∧ ¬p v) ∨ (¬p u ∧ p v) := by
    cases hu : side u <;> cases hv : side v <;> simp_all [p]
  rcases casesSide with h | h
  · have hu := left u h.1
    have hv := right v h.2
    change min (f (u.castAdd d)) (f (v.castAdd d)) < f (w.natAdd c) ∧
      f (w.natAdd c) < max (f (u.castAdd d)) (f (v.castAdd d))
    have huv : f (u.castAdd d) ≤ f (v.castAdd d) := by omega
    rw [min_eq_left huv, max_eq_right huv]
    exact ⟨by omega, by omega⟩
  · have hu := right u h.1
    have hv := left v h.2
    change min (f (u.castAdd d)) (f (v.castAdd d)) < f (w.natAdd c) ∧
      f (w.natAdd c) < max (f (u.castAdd d)) (f (v.castAdd d))
    have huv : f (v.castAdd d) ≤ f (u.castAdd d) := by omega
    rw [min_eq_right huv, max_eq_left huv]
    exact ⟨by omega, by omega⟩

private theorem enough_padding {c d k : ℕ} (es : List (Fin c × Fin c))
    (hsize : c * es.length < d) :
    (∃ f : Fin (c + d) ≃ Fin (c + d),
      d * k ≤ ((es.map (fun e => finEdge e (Nat.le_add_right c d))).map (gap f)).sum) ↔
    ∃ side : Fin c → Bool, k ≤ es.countP (fun e => side e.1 != side e.2) := by
  classical
  let events (f : Fin (c + d) ≃ Fin (c + d)) (w : Fin (c + d)) :=
    es.countP (fun e => decide (separates f w (finEdge e (Nat.le_add_right c d))))
  have sum_eq (f : Fin (c + d) ≃ Fin (c + d)) :
      ((es.map (fun e => finEdge e (Nat.le_add_right c d))).map (gap f)).sum =
        (∑ w : Fin c, events f (w.castAdd d)) + ∑ w : Fin d, events f (w.natAdd c) := by
    rw [sum_gap_by_position, Fin.sum_univ_add]
    simp [events, List.countP_map, Function.comp_def]
  constructor
  · rintro ⟨f, hf⟩
    by_contra! bad
    have hk : 0 < k := by simpa using bad (fun _ => false)
    have hc : (∑ w : Fin c, events f (w.castAdd d)) ≤ c * es.length := by
      calc
        _ ≤ ∑ _ : Fin c, es.length := Finset.sum_le_sum fun _ _ => List.countP_le_length
        _ = _ := by simp
    have hd : (∑ w : Fin d, events f (w.natAdd c)) ≤ d * (k - 1) := by
      refine le_trans (Finset.sum_le_sum (g := fun _ => k - 1) (fun w _ => ?_)) (by simp)
      let side (u : Fin c) := decide (f (u.castAdd d) < f (w.natAdd c))
      have he : events f (w.natAdd c) ≤ es.countP (fun e => side e.1 != side e.2) := by
        apply List.countP_mono_left
        intro e _ he
        simp only [decide_eq_true_eq, separates] at he
        simp only [side, bne_iff_ne, ne_eq, decide_eq_decide]
        change min (f (e.1.castAdd d)) (f (e.2.castAdd d)) < f (w.natAdd c) ∧
          f (w.natAdd c) < max (f (e.1.castAdd d)) (f (e.2.castAdd d)) at he
        obtain ⟨h₁, h₂⟩ := he
        rcases le_total (f (e.1.castAdd d)) (f (e.2.castAdd d)) with hh | hh
        · rw [min_eq_left hh] at h₁
          rw [max_eq_right hh] at h₂
          exact fun h => (not_lt_of_ge h₂.le) (h.mp h₁)
        · rw [min_eq_right hh] at h₁
          rw [max_eq_left hh] at h₂
          exact fun h => (not_lt_of_ge h₂.le) (h.mpr h₁)
      exact he.trans (by have := bad side; omega)
    rw [sum_eq] at hf
    have hm : d * (k - 1) + d = d * k := by
      have he : (k - 1).succ = k := by omega
      rw [← Nat.mul_succ, he]
    omega
  · rintro ⟨side, hside⟩
    obtain ⟨f, ho⟩ := padding_order (d := d) side
    refine ⟨f, ?_⟩
    have hb (w : Fin d) : k ≤ events f (w.natAdd c) := by
      refine hside.trans (List.countP_mono_left (fun e _ he => ?_))
      exact decide_eq_true (ho w e (by simpa using he))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun w _ => hb w)
    rw [sum_eq]
    exact (by simpa using hsum : d * k ≤ ∑ w : Fin d, events f (w.natAdd c)).trans
      (Nat.le_add_left _ _)

private def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

private def otherPairs {n : ℕ} (e : Fin n × Fin n) : List (Fin n × Fin n) :=
  (allPairs n).filter fun p => p.1 != p.2 && p != e

private def totalGap (n : ℕ) : ℕ := ((allPairs n).map (gap (Equiv.refl _))).sum

private theorem allPairs_nodup (n : ℕ) : (allPairs n).Nodup := by
  change ((List.finRange n) ×ˢ (List.finRange n)).Nodup
  exact (List.nodup_finRange n).product (List.nodup_finRange n)

private theorem mem_allPairs {n : ℕ} (e : Fin n × Fin n) : e ∈ allPairs n := by
  rcases e with ⟨a, b⟩
  simp [allPairs, List.mem_flatMap, List.mem_map]

private theorem sum_allPairs {n : ℕ} (h : Fin n × Fin n → ℕ) :
    ((allPairs n).map h).sum = ∑ u : Fin n, ∑ v : Fin n, h (u, v) := by
  have row (u : Fin n) : (((List.finRange n).map fun v => (u, v)).map h).sum =
      ∑ v : Fin n, h (u, v) := by
    simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have rows (l : List (Fin n)) :
      ((l.flatMap fun u => (List.finRange n).map fun v => (u, v)).map h).sum =
        (l.map fun u => ∑ v : Fin n, h (u, v)).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        row, ih]
  rw [allPairs, rows]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem totalGap_perm {n : ℕ} (f : Fin n ≃ Fin n) :
    ((allPairs n).map (gap f)).sum = totalGap n := by
  rw [sum_allPairs, totalGap, sum_allPairs]
  have h (u : Fin n) : (∑ v : Fin n, gap f (u, v)) =
      ∑ v : Fin n, gap (Equiv.refl _) (f u, v) :=
    Equiv.sum_comp f (fun v => gap (Equiv.refl _) (f u, v))
  simp_rw [h]
  exact Equiv.sum_comp f (fun u => ∑ v : Fin n, gap (Equiv.refl _) (u, v))

private theorem one_complement {n : ℕ} (e : Fin n × Fin n) (he : e.1 ≠ e.2)
    (f : Fin n ≃ Fin n) : ((otherPairs e).map (gap f)).sum + gap f e = totalGap n := by
  let edges := (allPairs n).toFinset
  let good := edges.filter (fun p => p.1 ≠ p.2 ∧ p ≠ e)
  have he' : e ∈ edges := List.mem_toFinset.mpr (mem_allPairs e)
  have hg : good = (otherPairs e).toFinset := by
    ext a
    simp [good, edges, otherPairs]
  have hn : (otherPairs e).Nodup := (allPairs_nodup n).filter _
  rw [← List.sum_toFinset _ hn, ← hg, ← totalGap_perm f, ← List.sum_toFinset _ (allPairs_nodup n)]
  change (∑ p ∈ good, gap f p) + _ = ∑ p ∈ edges, gap f p
  have hfilter : (∑ p ∈ edges.filter (fun p => ¬(p.1 ≠ p.2 ∧ p ≠ e)), gap f p) = gap f e := by
    rw [← Finset.sum_singleton (f := gap f) e]
    symm
    apply Finset.sum_subset
    · simp [he', he]
    · intro a ha hn
      have hne : a ≠ e := by simpa using hn
      have hdiag : a.1 = a.2 := by
        simpa [hne] using (Finset.mem_filter.mp ha).2
      simp [gap, hdiag]
  rw [← hfilter]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem all_complements {n : ℕ} (es : List (Fin n × Fin n))
    (he : ∀ e ∈ es, e.1 ≠ e.2) (f : Fin n ≃ Fin n) :
    ((es.flatMap otherPairs).map (gap f)).sum + (es.map (gap f)).sum =
      es.length * totalGap n := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h₁ := one_complement e (he e (by simp)) f
    have h₂ := ih fun e hm => he e (List.mem_cons_of_mem _ hm)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_cons, Nat.succ_mul]
    omega

private theorem totalGap_gt {c d : ℕ} (hc : 3 ≤ c) : d < totalGap (c + d) := by
  let n := c + d
  let p : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  have h : gap (Equiv.refl _) p ≤ totalGap n := by
    rw [totalGap, ← List.sum_toFinset _ (allPairs_nodup n)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr (mem_allPairs p))
  change Nat.dist 0 (n - 1) - 1 ≤ totalGap n at h
  simp only [Nat.dist, n] at h
  omega

private def cutBudget (n d m k : ℕ) : ℕ := m * totalGap n - d * k

private theorem storage_of_cut {c d k : ℕ} (hc : 3 ≤ c) (es : List (Fin c × Fin c))
    (he : ∀ e ∈ es, e.1 ≠ e.2) (hsize : c * es.length < d)
    (hk : k ≤ es.length) (hn : 0 < es.length) :
    let ws := (es.map (fun e => finEdge e (Nat.le_add_right c d))).flatMap otherPairs
    let i := storageInstance ws (cutBudget (c + d) d es.length k)
    (WellFormed i ∧ RootedTreeStorageAssignmentFeasible i) ↔
      ∃ side : Fin c → Bool, k ≤ es.countP (fun e => side e.1 != side e.2) := by
  dsimp only
  let lift := es.map (fun e => finEdge e (Nat.le_add_right c d))
  let ws := lift.flatMap otherPairs
  let K := cutBudget (c + d) d es.length k
  have hl : ∀ e ∈ lift, e.1 ≠ e.2 := by
    intro e hm h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact he p hp (Fin.ext (congrArg (fun v : Fin (c + d) => v.val) h))
  have hw : ∀ e ∈ ws, e.1 ≠ e.2 := by
    intro e hm
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
    exact (by simpa [otherPairs] using (List.mem_filter.mp hm).2 : e.1 ≠ e.2 ∧ e ≠ p).1
  have hmul : d * k < es.length * totalGap (c + d) :=
    ((Nat.mul_le_mul_left d hk).trans_eq (Nat.mul_comm _ _)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (totalGap_gt hc) hn)
  have hK : 0 < K := Nat.sub_pos_of_lt hmul
  have hs : WellFormed (storageInstance ws K) := by
    refine ⟨fun S hm => ?_, hK⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨List.nodup_range, fun _ h => List.mem_range.mp h⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hne : e.1.val ≠ e.2.val := fun h => hw e he (Fin.ext h)
      simp [pairRequest, hne]
  rw [and_iff_right hs, ← enough_padding es hsize]
  have balance (f : Fin (c + d) ≃ Fin (c + d)) :
      (ws.map (gap f)).sum ≤ K ↔ d * k ≤ (lift.map (gap f)).sum := by
    have h := all_complements lift hl f
    change (ws.map (gap f)).sum + (lift.map (gap f)).sum = lift.length * totalGap (c + d) at h
    have hl' : lift.length = es.length := List.length_map _
    rw [hl'] at h
    unfold K cutBudget
    omega
  exact ⟨fun h => by
    obtain ⟨f, hf⟩ := full_and_pairs_sound ws hw h
    exact ⟨f, (balance f).mp hf⟩,
    fun ⟨f, hf⟩ => full_and_pairs_complete (by omega) ws hw f ((balance f).mpr hf)⟩

private def coreSize (n : ℕ) := 3 * (n + 1) + 1

private theorem gadgetEdges_spec {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ gadgetEdges n es, e.1 < coreSize n ∧ e.2 < coreSize n ∧ e.1 ≠ e.2 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    have hv' := List.mem_range.mp hv
    simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [coreSize, colorVertex] <;> omega
  · obtain ⟨xy, hxy, he⟩ := List.mem_flatMap.mp he
    obtain ⟨j, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hu, hv, huv⟩ := hb xy hxy
    have hj := j.isLt
    simp only [colorEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [coreSize, colorVertex] <;> omega

private theorem length_gadgetEdges (n : ℕ) (es : List Edge) :
    (gadgetEdges n es).length = 6 * (n + 1) + 9 * es.length := by
  simp [gadgetEdges, List.length_flatMap, vertexEdges, colorEdges, Nat.mul_comm]

private def natOtherPairs (n : ℕ) (e : Edge) : List (List ℕ) :=
  (List.range n).flatMap fun u => (List.range n).flatMap fun v =>
    if u ≠ v ∧ (u, v) ≠ e then [[u, v]] else []

private theorem val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.finRange]

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    (List.range n |>.map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Fin.sum_univ_eq_sum_range]

private theorem otherPairs_request {n : ℕ} (e : Fin n × Fin n) :
    (otherPairs e).map pairRequest = natOtherPairs n (e.1.val, e.2.val) := by
  rw [natOtherPairs, ← val_finRange]
  simp only [otherPairs, allPairs, List.filter_flatMap, List.map_flatMap, List.filter_map,
    List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro a _
  induction List.finRange n with
  | nil => rfl
  | cons b bs ih =>
    let keep := ((a != b) && ((a, b) != e))
    have same : (a.val ≠ b.val ∧ (a.val, b.val) ≠ (e.1.val, e.2.val)) ↔ keep = true := by
      simp [keep, Prod.ext_iff, Fin.ext_iff]
    rw [List.filter_cons, List.flatMap_cons]
    change List.map _ (if keep then _ else _) = (if _ then _ else _) ++ _
    split
    · rename_i hk
      split
      · rw [List.map_cons, ih]
        rfl
      · rename_i excluded
        exact (excluded (same.mpr hk)).elim
    · rename_i hk
      split
      · rename_i included
        exact (hk (same.mp included)).elim
      · exact ih

private def padding (n m : ℕ) := coreSize n * m + 1

private def fromColor (n : ℕ) (es : List Edge) : RootedTreeStorageAssignmentInstance :=
  let g := gadgetEdges n es
  let d := padding n g.length
  let N := coreSize n + d
  (N, List.range N :: g.flatMap (natOtherPairs N), cutBudget N d g.length (goalCut n es))

private theorem fromColor_iff {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (fromColor n es) ∧ RootedTreeStorageAssignmentFeasible (fromColor n es) ↔
      ∃ f, ColProper f es := by
  let g := gadgetEdges n es
  let t (e : {e // e ∈ g}) : Fin (coreSize n) × Fin (coreSize n) :=
    (⟨e.val.1, (gadgetEdges_spec hb _ e.property).1⟩,
      ⟨e.val.2, (gadgetEdges_spec hb _ e.property).2.1⟩)
  let gs := g.attach.map t
  let d := padding n g.length
  let N := coreSize n + d
  have hg : gs.length = g.length := by simp [gs]
  have hn : 0 < gs.length := by rw [hg, length_gadgetEdges]; omega
  have hk : goalCut n es ≤ gs.length := by rw [hg, length_gadgetEdges]; unfold goalCut; omega
  have hne : ∀ e ∈ gs, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact fun h => (gadgetEdges_spec hb _ a.property).2.2 (congrArg Fin.val h)
  have hs := storage_of_cut (d := d) (k := goalCut n es) (by unfold coreSize; omega) gs hne
    (by simp [d, padding, hg]) hk hn
  have heq : storageInstance
        ((gs.map (fun e => finEdge e (Nat.le_add_right (coreSize n) d))).flatMap otherPairs)
        (cutBudget N d gs.length (goalCut n es)) = fromColor n es := by
    simp only [fromColor, g, d, N, hg, storageInstance, List.map_flatMap, List.flatMap_map]
    congr 3
    simp only [gs, List.flatMap_map, otherPairs_request]
    have h := congrArg (fun l : List Edge => l.flatMap (natOtherPairs N))
      (List.attach_map_subtype_val g)
    simpa only [List.flatMap_map, t, finEdge, Fin.val_castLE, Prod.mk.eta] using h
  dsimp only at hs
  rw [heq] at hs
  rw [hs]
  have hcount (s : ℕ → Bool) :
      gs.countP (fun e => s e.1.val != s e.2.val) = g.countP (crosses s) := by
    calc
      _ = (g.attach.map Subtype.val).countP (crosses s) := by
        simp only [gs, List.countP_map, Function.comp_def, t, crosses]
      _ = _ := by rw [List.attach_map_subtype_val]
  constructor
  · rintro ⟨s, hs⟩
    let s' (v : ℕ) := if hv : v < coreSize n then s ⟨v, hv⟩ else false
    have hh : gs.countP (fun e => s e.1 != s e.2) = g.countP (crosses s') := by
      rw [← hcount s']
      simp [s']
    exact ⟨_, coloring_from_cut s' (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) (hh ▸ hs)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨s, h⟩ := cut_from_coloring (n := n) hf
    exact ⟨fun v => s v.val, (hcount s).symm ▸ h.ge⟩

open BitstringEncoding Computability ComplexityTheory Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyBinaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl (fun x => ?_)
  let S := Function.update (β := fun k => List (EmitSS.Γ k)) (fun _ => [])
    EmitSS.K.A (x.map fun _ => EmitSS.U)
  have ha : S .A = TM2Program.cnt EmitSS.U x.length := by simp [S, TM2Program.cnt]
  obtain ⟨v, St, hr, ho, -⟩ := UnaryNat.run_raw x.length [] false S ha rfl rfl rfl rfl
  exact ⟨v, St, by simpa [S] using hr, by simpa using ho⟩

-- A downward counter, with space reserved for the output that its remaining steps may write.
private noncomputable def tableState (q : Polynomial ℕ) (w out : Bits) : Bits :=
  delimit w ++ (delimit (List.replicate (q.eval w.length * w.length) false) ++ out)

private noncomputable def tableStep (q : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  let w := firstFrame s
  let rest := afterFrame w
  let w' := delimit (firstFrame w) ++ rest.tail
  let s' := tableState q w' (emit w' ++ afterFrame (afterFrame s))
  if rest.isEmpty then s else if decide (s'.length ≤ s.length) then s' else s

private theorem tableStep_spec (q : Polynomial ℕ) (emit : Bits → Bits)
    (hq : ∀ w, (emit w).length ≤ q.eval w.length) (c t out : Bits) (b : Bool) :
    tableStep q emit (tableState q (delimit c ++ b :: t) out) =
      tableState q (delimit c ++ t) (emit (delimit c ++ t) ++ out) := by
  let w := delimit c ++ t
  let old := delimit c ++ b :: t
  have hlen : old.length = w.length + 1 := by simp [old, w, Nat.add_assoc]
  have hm : q.eval w.length ≤ q.eval old.length := by
    rw [hlen]
    exact TM2Composition.eval_mono q (Nat.le_succ _)
  have hmul := Nat.mul_le_mul_right w.length hm
  have hcap := hq w
  have hnew : q.eval w.length * w.length + (emit w).length ≤
      q.eval old.length * old.length := by
    calc
      _ ≤ q.eval old.length * w.length + q.eval old.length :=
        Nat.add_le_add hmul (hcap.trans hm)
      _ = _ := by rw [hlen, Nat.mul_succ]
  have hfit : (tableState q w (emit w ++ out)).length ≤ (tableState q old out).length := by
    simp only [tableState, List.length_append, length_delimit, List.length_replicate,
      hlen]
    rw [hlen] at hnew
    omega
  have h₁ : firstFrame (tableState q old out) = old := firstFrame_delimit _ _
  have h₂ : afterFrame (afterFrame (tableState q old out)) = out := by
    simp [tableState]
  change tableStep q emit (tableState q old out) = tableState q w (emit w ++ out)
  simp only [tableStep, h₁, h₂, old, firstFrame_delimit, afterFrame_delimit, List.tail_cons,
    List.isEmpty_cons, Bool.false_eq_true, ite_false]
  exact ite_eq_left (decide_eq_true hfit)

private theorem tableRun (q : Polynomial ℕ) (emit : Bits → ℕ → Bits)
    (hq : ∀ w, (emit (firstFrame w) (afterFrame w).length).length ≤ q.eval w.length)
    (c t out : Bits) (k : ℕ) (hk : t.length ≤ k) :
    (tableStep q (fun w => emit (firstFrame w) (afterFrame w).length))^[k]
        (tableState q (delimit c ++ t) out) =
      tableState q (delimit c) ((List.range t.length).flatMap (emit c) ++ out) := by
  induction t generalizing out k with
  | nil =>
    have ht : tableStep q (fun w => emit (firstFrame w) (afterFrame w).length)
        (tableState q (delimit c) out) = tableState q (delimit c) out := by
      have hnil : afterFrame (delimit c) = [] := by simpa using afterFrame_delimit c []
      simp [tableStep, tableState, hnil]
    simpa using Function.iterate_fixed ht k
  | cons b t ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, tableStep_spec _ _ hq]
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [ih _ _ (by simpa using hk)]
      simp [List.range_succ, List.append_assoc]

private theorem polyTable (emit : Bits → ℕ → Bits)
    (hf : IsPolyTime (fun w => emit (firstFrame w) (afterFrame w).length))
    {c t : Bits → Bits} (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime (fun x => (List.range (t x).length).flatMap (emit (c x))) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hf
  have hstate {w out : Bits → Bits} (hw : IsPolyTime w) (ho : IsPolyTime out) :
      IsPolyTime fun x => tableState q (w x) (out x) := by
    have hp := polySize (q * Polynomial.X)
    simp only [Polynomial.eval_mul, Polynomial.eval_X] at hp
    exact polyPack hw (polyPack (hw.comp hp) ho)
  have hrest := polyFirstFrame.comp polyAfterFrame
  have hnew := polyPack (polyFirstFrame.comp polyFirstFrame) (hrest.comp polyTail)
  have hs := hstate hnew (polyAppend (hnew.comp hf) (polyAfterFrame.comp polyAfterFrame))
  have hcheck := (polyPair polyId hs).comp polyLengthLe
  have hp : IsPolyTime (tableStep q (fun w => emit (firstFrame w) (afterFrame w).length)) :=
    polyIte (hrest.comp polyIsEmpty) polyId (polyIte hcheck hs polyId)
  have hi := hp.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, tableStep, Nat.add_zero]
    split
    · rfl
    · split
      · rename_i h
        exact Nat.mul_le_mul_left 3 (of_decide_eq_true h)
      · rfl)
  have hin := hstate (polyPack hc ht) (polyConst [])
  convert (hin.comp hi).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  simp only [Function.comp_apply]
  rw [tableRun q emit hq, List.append_nil]
  · simp [tableState]
  · simp only [length_bitEncode_bits, tableState, length_delimit, List.length_append]
    omega

private def cancelUnary (s : Bits) : Bits :=
  if (afterFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem cancelUnary_run (a b : Bits) (k : ℕ) (hk : b.length ≤ k) :
    firstFrame (cancelUnary^[k] (delimit a ++ b)) = a.drop b.length := by
  induction b generalizing a k with
  | nil =>
    have hh : cancelUnary (delimit a ++ []) = delimit a ++ [] := by
      simp only [cancelUnary, afterFrame_delimit, List.isEmpty_nil, ite_true]
    rw [Function.iterate_fixed hh]
    exact firstFrame_delimit a []
  | cons u b ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      simpa [cancelUnary, List.drop_tail] using ih a.tail k (by simpa using hk)

private theorem polyUnarySub {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x).drop (b x).length) := by
  have hs : IsPolyTime cancelUnary :=
    polyIte (polyAfterFrame.comp polyIsEmpty) polyId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 0 (fun s => by
    simp only [cancelUnary, length_bitEncode_bits, Nat.add_zero]
    split
    · rfl
    · rename_i h
      have hl := length_frames s
      have hn : (afterFrame s).length ≠ 0 := by
        intro he
        exact h (by simp [List.length_eq_zero_iff.mp he])
      simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  convert ((polyPack ha hb).comp hi).comp polyFirstFrame using 2 with x
  simp only [Function.comp_apply]
  rw [cancelUnary_run]
  simp only [length_bitEncode_bits, length_delimit, List.length_append]
  omega

private def unary (n : ℕ) : Bits := List.replicate n true

@[simp] private theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

private theorem polyToUnary : IsPolyTime (fun x : Bits => unary x.length) := by
  have h := polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()
  convert h using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, unary, List.replicate_succ, ← ih]

-- Bit-string operations used to assemble the canonical encoding.
private structure Builder where
  run : Bits → Bits
  poly : IsPolyTime run

namespace Builder

private def input : Builder := ⟨id, polyId⟩
private def const (s : Bits) : Builder := ⟨fun _ => s, polyConst s⟩
private def comp (f g : Builder) : Builder := ⟨fun s => g.run (f.run s), f.poly.comp g.poly⟩
private def front : Builder := ⟨firstFrame, polyFirstFrame⟩
private def back : Builder := ⟨afterFrame, polyAfterFrame⟩
private def append (f g : Builder) : Builder :=
  ⟨fun s => f.run s ++ g.run s, polyAppend f.poly g.poly⟩
private def frame (f : Builder) : Builder := f.comp ⟨delimit, polyDelimit⟩
private def pack (f g : Builder) : Builder := f.frame.append g
private def binary (f : Builder) : Builder := f.comp ⟨fun s => encodeNat s.length, polyBinaryLength⟩
private def count (f : Builder) : Builder :=
  f.comp ⟨marks [true], polyBlocks [] (fun _ => []) (fun _ => [true])⟩
private def atIndex (idx data : Builder) : Builder :=
  ⟨fun s => frameAt (idx.run s) (data.run s), polyFrameAt idx.poly data.poly⟩
private def sub (f g : Builder) : Builder :=
  ⟨fun s => (f.run s).drop (g.run s).length, polyUnarySub f.poly g.poly⟩
private def plus (f g : Builder) : Builder :=
  ⟨fun s => encodeNat (decodeNat (f.run s) + decodeNat (g.run s)), polyEncodeAdd f.poly g.poly⟩

private def loop (data count body : Builder) : Builder where
  run s := (List.range (count.run s).length).flatMap fun i =>
    body.run (delimit (data.run s) ++ unary i)
  poly := polyTable (fun c i => body.run (delimit c ++ unary i))
    ((polyPack polyFirstFrame (polyAfterFrame.comp polyToUnary)).comp body.poly)
    data.poly count.poly

private def mul (f g : Builder) : Builder := loop f g front

private def branchEq (l r yes no : Builder) : Builder :=
  ⟨fun s => if decodeNat (l.run s) = decodeNat (r.run s) then yes.run s else no.run s, by
    simpa only [decide_eq_true_eq] using polyIte (polyNatEq l.poly r.poly) yes.poly no.poly⟩

private theorem loop_apply (data count body : Builder) (s : Bits) :
    (loop data count body).run s = (List.range (count.run s).length).flatMap fun i =>
      body.run (delimit (data.run s) ++ unary i) := rfl

private theorem length_mul (f g : Builder) (s : Bits) :
    ((f.mul g).run s).length = (f.run s).length * (g.run s).length := by
  simp [mul, loop_apply, front, List.length_flatMap, Nat.mul_comm]

private theorem atIndex_encode {α : Type*} [BitstringEncoding α]
    (l : List α) {i : ℕ} (hi : i < l.length) :
    frameAt (encodeNat i) (bitEncode l) = bitEncode l[i] := by
  rw [frameAt, bitEncode_eq_flatMap]
  have h := undelimitBlocks_flatten_delimit (l.map bitEncode)
  simp only [List.map_map, Function.comp_def] at h
  rw [List.flatMap_def, h]
  simp [hi]

private theorem count_encode {α : Type*} [BitstringEncoding α] (l : List α) :
    marks [true] (bitEncode l) = unary l.length := by
  rw [bitEncode_eq_flatMap]
  simpa [List.flatMap_def, List.map_map, Function.comp_def, unary] using
    (marks_frames (l.map bitEncode) [true])

private theorem table_encode {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (l : List α) (encode : Bits → Bits) (f : α → List β)
    (h : ∀ a ∈ l, encode (bitEncode a) = bitEncode (f a)) :
    ((List.range l.length).flatMap fun i =>
      encode (frameAt (encodeNat i) (bitEncode l))) = bitEncode (l.flatMap f) := by
  have hget : (List.finRange l.length).map (fun i => l[i]) = l := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_get l
  calc
    _ = ((List.finRange l.length).map (fun i => l[i])).flatMap (fun a => bitEncode (f a)) := by
      rw [← val_finRange, List.flatMap_map, List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      rw [atIndex_encode l i.isLt]
      exact h _ (List.getElem_mem _)
    _ = l.flatMap (fun a => bitEncode (f a)) := by rw [hget]
    _ = _ := by simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

end Builder

open Builder

private def empty : Builder := Builder.const []
private def one : Builder := Builder.const [true]
private def number (n : ℕ) : Builder := Builder.const (encodeNat n)

private def paletteVertex (v : Builder) (j : ℕ) : Builder :=
  ((v.plus v).plus v).plus (number (j + 1))

private def edgeEntry (a b : Builder) : Builder := (a.pack b).frame

private def vertexChunk : Builder :=
  let v := back.binary
  let a := paletteVertex v 0
  let b := paletteVertex v 1
  let c := paletteVertex v 2
  (edgeEntry (number 0) a).append ((edgeEntry (number 0) b).append
    ((edgeEntry (number 0) c).append ((edgeEntry a b).append
      ((edgeEntry a c).append (edgeEntry b c)))))

private def edgeChunk (j : Fin 3) : Builder :=
  let a := paletteVertex front j.val
  let b := paletteVertex back j.val
  (edgeEntry (number 0) a).append ((edgeEntry (number 0) b).append (edgeEntry a b))

private def edgeChunks : Builder := (edgeChunk 0).append ((edgeChunk 1).append (edgeChunk 2))

private def gadgetList (vertices edges : Builder) : Builder :=
  (loop empty vertices vertexChunk).append
    (loop edges edges.count ((atIndex back.binary front).comp edgeChunks))

private theorem encode_edge (u v : ℕ) :
    bitEncode ((u, v) : Edge) = delimit (encodeNat u) ++ encodeNat v := rfl

private theorem encode_empty {α : Type*} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem paletteVertex_spec {v : Builder} {x : Bits} {n : ℕ}
    (h : v.run x = encodeNat n) (j : ℕ) :
    (paletteVertex v j).run x = encodeNat (colorVertex n j) := by
  simp only [paletteVertex, plus, h, number, Builder.const, decode_encodeNat]
  congr 1
  unfold colorVertex
  omega

private theorem vertexChunk_spec (v : ℕ) :
    vertexChunk.run (delimit [] ++ unary v) = bitEncode (vertexEdges v) := by
  have h : back.run (delimit [] ++ unary v) = unary v := afterFrame_delimit _ _
  have hv : back.binary.run (delimit [] ++ unary v) = encodeNat v := by simp [binary, comp, h]
  simp only [vertexChunk, paletteVertex_spec hv, vertexEdges, edgeEntry, number, Builder.const,
    append, frame, pack, comp, bitEncode_cons, encode_edge, encode_empty, List.append_nil]

private theorem edgeChunk_spec (j : Fin 3) (e : Edge) :
    (edgeChunk j).run (bitEncode e) = bitEncode (colorEdges e j) := by
  have h₁ : front.run (bitEncode e) = encodeNat e.1 := firstFrame_delimit _ _
  have h₂ : back.run (bitEncode e) = encodeNat e.2 := afterFrame_delimit _ _
  simp only [edgeChunk, paletteVertex_spec h₁, paletteVertex_spec h₂, edgeEntry, number,
    Builder.const, append, frame, pack, comp, colorEdges, bitEncode_cons, encode_edge,
    encode_empty, List.append_nil]

private theorem gadgetList_spec (vertices edges : Builder) (x : Bits) (n : ℕ) (es : List Edge)
    (hv : (vertices.run x).length = n + 1) (he : edges.run x = bitEncode es) :
    (gadgetList vertices edges).run x = bitEncode (gadgetEdges n es) := by
  simp only [gadgetList, append, loop_apply]
  have h₁ : ((List.range (n + 1)).flatMap fun v => bitEncode (vertexEdges v)) =
      bitEncode ((List.range (n + 1)).flatMap vertexEdges) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_assoc]
  have h₂ : ((List.range es.length).flatMap fun i =>
      edgeChunks.run (frameAt (encodeNat i) (bitEncode es))) =
      bitEncode (es.flatMap fun e => (List.finRange 3).flatMap (colorEdges e)) := by
    apply table_encode
    intro e _
    simp only [edgeChunks, append, edgeChunk_spec]
    change _ = bitEncode (colorEdges e 0 ++ colorEdges e 1 ++ colorEdges e 2)
    simp only [bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
  have h₃ : ∀ i, ((atIndex back.binary front).comp edgeChunks).run
      (delimit (bitEncode es) ++ unary i) =
      edgeChunks.run (frameAt (encodeNat i) (bitEncode es)) := by
    intro i
    simp [comp, atIndex, binary, front, back]
  have hcount : (edges.count.run x).length = es.length := by
    simp only [count, comp, he, count_encode, length_unary]
  simp only [hv, he, hcount, empty, Builder.const, vertexChunk_spec, h₃, h₁, h₂]
  simp only [gadgetEdges, bitEncode_eq_flatMap, List.flatMap_append]

private def rankCount : Builder :=
  loop Builder.input Builder.input (loop Builder.input front
    (let a := front.comp back
     let b := back
     (a.sub (b.append one)).append (b.sub (a.append one))))

private theorem rankCount_spec (x : Bits) :
    (rankCount.run x).length = totalGap x.length := by
  simp only [rankCount, loop_apply, Builder.input, id_eq, front, firstFrame_delimit,
    List.length_flatMap]
  rw [totalGap, sum_allPairs]
  simp only [comp, back, sub, append, one, Builder.const, firstFrame_delimit, afterFrame_delimit,
    List.length_append, List.length_drop, length_unary, List.length_cons, List.length_nil,
    gap, Equiv.refl_apply]
  rw [sum_range_list]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_range_list]
  apply Finset.sum_congr rfl
  intro b _
  unfold Nat.dist
  omega

private def allVertexChunk : Builder :=
  (loop empty Builder.input back.binary.frame).frame

private theorem allVertexChunk_spec (x : Bits) :
    allVertexChunk.run x = delimit (bitEncode (List.range x.length)) := by
  rw [allVertexChunk]
  change delimit _ = delimit _
  congr 1
  simp [loop_apply, frame, comp, empty, Builder.const, Builder.input, binary, back,
    bitEncode_eq_flatMap]

-- Input is the unary size in the first frame and an excluded pair in the suffix.
private def otherPairChunk : Builder :=
  loop Builder.input front (loop Builder.input (front.comp front) (
    let left := (front.comp back).binary
    let right := back.binary
    let excluded := front.comp (front.comp back)
    let a := excluded.comp front
    let b := excluded.comp back
    let request := (left.frame.append right.frame).frame
    branchEq left right empty (branchEq left a (branchEq right b empty request) request)))

private theorem otherPairChunk_spec (s : Bits) (e : Edge) :
    otherPairChunk.run (delimit s ++ bitEncode e) = bitEncode (natOtherPairs s.length e) := by
  simp only [otherPairChunk, loop_apply, Builder.input, id_eq, comp, front, back,
    firstFrame_delimit]
  rw [natOtherPairs, bitEncode_eq_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro a _
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro b _
  obtain ⟨u, v⟩ := e
  simp only [branchEq, binary, comp, firstFrame_delimit, afterFrame_delimit,
    append, frame, length_unary, empty, Builder.const]
  have h₁ : firstFrame (bitEncode (u, v)) = encodeNat u := firstFrame_delimit _ _
  have h₂ : afterFrame (bitEncode (u, v)) = encodeNat v := afterFrame_delimit _ _
  simp only [h₁, h₂, decode_encodeNat]
  by_cases hab : a = b
  · simp [hab]
  by_cases hu : a = u <;> by_cases hv : b = v <;>
    simp_all [bitEncode_cons, encode_empty]

private def otherPairList (size edges : Builder) : Builder :=
  loop (size.pack edges) edges.count
    (((front.comp front).pack (atIndex back.binary (front.comp back))).comp otherPairChunk)

private theorem otherPairList_spec (size edges : Builder) (x : Bits) (es : List Edge)
    (he : edges.run x = bitEncode es) :
    (otherPairList size edges).run x =
      bitEncode (es.flatMap (natOtherPairs (size.run x).length)) := by
  unfold otherPairList
  rw [loop_apply]
  simp only [count, comp, he, count_encode, length_unary, pack, frame, append, atIndex, binary,
    front, back, firstFrame_delimit, afterFrame_delimit]
  refine table_encode es (fun w => otherPairChunk.run (delimit (size.run x) ++ w)) _ ?_
  intro e _
  exact otherPairChunk_spec (size.run x) e

private def times (n : ℕ) (a : Builder) : Builder := a.mul (Builder.const (unary n))

private def storageBuilder (vertices edges : Builder) : Builder :=
  let verts := vertices.append one
  let gadgets := gadgetList verts edges
  let core := (times 3 verts).append one
  let m := gadgets.count
  let padding := (core.mul m).append one
  let size := core.append padding
  let cut := (times 4 verts).append (times 6 edges.count)
  let budget := ((size.comp rankCount).mul m).sub (padding.mul cut)
  size.binary.pack (((size.comp allVertexChunk).append (otherPairList size gadgets)).pack
    budget.binary)

private theorem storageBuilder_spec (vertices edges : Builder) (x : Bits) (n : ℕ) (es : List Edge)
    (hv : (vertices.run x).length = n) (he : edges.run x = bitEncode es) :
    (storageBuilder vertices edges).run x = bitEncode (fromColor n es) := by
  let vs := vertices.append one
  let gs := gadgetList vs edges
  let c := (times 3 vs).append one
  let m := gs.count
  let d := (c.mul m).append one
  let sz := c.append d
  let ct := (times 4 vs).append (times 6 edges.count)
  have hv' : (vs.run x).length = n + 1 := by simp [vs, append, one, Builder.const, hv]
  have hg : gs.run x = bitEncode (gadgetEdges n es) := gadgetList_spec _ _ _ _ _ hv' he
  have hm : (m.run x).length = (gadgetEdges n es).length := by
    simp [m, count, comp, hg, count_encode]
  have hc : (c.run x).length = coreSize n := by
    simp [c, times, length_mul, append, one, Builder.const, hv', coreSize, Nat.mul_comm]
  have hd : (d.run x).length = padding n (gadgetEdges n es).length := by
    simp [d, append, length_mul, one, Builder.const, hm, hc, padding]
  have hs : (sz.run x).length = coreSize n + padding n (gadgetEdges n es).length := by
    simp [sz, append, hc, hd]
  have ht : (ct.run x).length = goalCut n es := by
    simp [ct, times, length_mul, append, hv', Builder.const, count, comp, he, count_encode,
      goalCut, Nat.mul_comm]
  have hbudget :
      ((((sz.comp rankCount).mul m).sub (d.mul ct)).run x).length =
        cutBudget (sz.run x).length (d.run x).length (m.run x).length (ct.run x).length := by
    simp [sub, length_mul, comp, rankCount_spec, cutBudget, Nat.mul_comm]
  have packInstance (size pairs budget : Builder) :
      (size.binary.pack (pairs.pack budget.binary)).run x =
        delimit (encodeNat (size.run x).length) ++
          (delimit (pairs.run x) ++ encodeNat (budget.run x).length) := rfl
  let budget := ((sz.comp rankCount).mul m).sub (d.mul ct)
  change (sz.binary.pack (((sz.comp allVertexChunk).append (otherPairList sz gs)).pack
    budget.binary)).run x = _
  rw [packInstance]
  change delimit (encodeNat (sz.run x).length) ++
    (delimit (allVertexChunk.run (sz.run x) ++ (otherPairList sz gs).run x) ++
      encodeNat (budget.run x).length) = _
  dsimp only [budget]
  rw [hbudget, allVertexChunk_spec, otherPairList_spec sz gs x _ hg, hs, hd, hm, ht]
  rfl

open GraphColoring.Hardness (convF_encodeE gad gad_good target colorable_target_iff)
open GraphColoring.Transducer (convF isPolyTime_convF)

private def buildStorage : Builder :=
  storageBuilder (times 3 Builder.input) (Builder.comp ⟨convF, isPolyTime_convF⟩ (back.comp front))

private theorem graphLength_bound (n : ℕ) (es : List Edge) :
    n + 3 * es.length ≤ 3 * (encodeE n es).length := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [encodeE_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem buildStorage_correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = rootedTreeStorageAssignmentDec (buildStorage.run (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hgood := (gad_good n es n le_rfl hr).2
  have h₁ : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hgood e he).2.1, (hgood e he).2.2.1, (hgood e he).2.2.2.1⟩
  have h₂ : ∀ e ∈ gad n es, e.1 < 3 * (encodeE n es).length ∧
      e.2 < 3 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(h₁ e he).1.trans_le (graphLength_bound n es),
      (h₁ e he).2.1.trans_le (graphLength_bound n es), (h₁ e he).2.2⟩
  have henc : ((Builder.comp ⟨convF, isPolyTime_convF⟩ (back.comp front)).run (encodeE n es)) =
      bitEncode (gad n es) := by
    simp only [comp, convF_encodeE, target, back, front]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    simp only [afterFrame_delimit, firstFrame_delimit]
  have hout : buildStorage.run (encodeE n es) =
      bitEncode (fromColor (3 * (encodeE n es).length) (gad n es)) :=
    storageBuilder_spec _ _ _ _ _
      (by rw [times, length_mul]; simp [Builder.input, Builder.const, Nat.mul_comm]) henc
  apply Bool.eq_iff_iff.mpr
  rw [hout, col3Dec_encodeE_eq_true, and_iff_right hr]
  simp only [rootedTreeStorageAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq,
    fromColor_iff h₂]
  exact (colorable_target_iff hb).symm.trans (colorable_iff_exists_colProper h₁)

/-- **SAT reduces to ROOTED TREE STORAGE ASSIGNMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR5]; Gavril (1977). -/
public theorem satDec_polyManyOneRed_rootedTreeStorageAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rootedTreeStorageAssignmentDec := by
  refine ⟨buildStorage.run ∘ reduceCol, isPolyTime_reduceCol.comp buildStorage.poly, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact buildStorage_correct n es hb

end MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment
