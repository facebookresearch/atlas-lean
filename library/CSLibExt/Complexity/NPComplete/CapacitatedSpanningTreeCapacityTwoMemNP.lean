/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwoDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Membership in NP for capacitated spanning trees of capacity two

A certificate carries the unweighted edge list and a colouring with at most `n` colours.
We compare that list with the input entry by entry and use the graph colouring verifier to
check its well-formedness. The whole certificate needs at most `100 (|x| + 1)²` bits.

Give each non-root vertex a depth, a budget slot and two vertex names. It must have a
neighbour of smaller depth with the same two names (unless that neighbour is the root).
Unit requirements must be named, and edges of length one need distinct budget slots.
Thus the two names are constant up to the last edge of a path to the root. Conversely,
a tree supplies them from the demands using that last edge. No path table is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwo

open MetaMathlibExt BitstringEncoding
open CapacitatedSpanningTree hiding WellFormed
open Finset SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)

private abbrev Inst := CapacitatedSpanningTreeInstance
/-- A row records the vertex, depth, slot and the two names shared by a branch.
Slot `n` means no charge; slots below `n` must be unique. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ) × List Row
private abbrev Edge := ℕ × ℕ × ℕ × ℕ

private def joins (e : Edge) (u v : ℕ) : Prop :=
  (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1)

private def localCheck (i : Inst) (R : List Row) (a : Row) : Prop :=
  a.1 = i.2.2.1 ∨
    (i.2.2.2.1.getD a.1 0 = 0 ∨
      (i.2.2.2.1.getD a.1 0 = 1 ∧ (a.1 = a.2.2.2.1 ∨ a.1 = a.2.2.2.2))) ∧
    ∃ b ∈ R, b.2.1 < a.2.1 ∧
      (b.1 = i.2.2.1 ∨ a.2.2.2 = b.2.2.2) ∧
      ∃ e ∈ i.2.1, joins e a.1 b.1 ∧
        (e.2.2.2 = 0 ∨ (a.2.2.1 < i.1 ∧ a.2.2.1 < i.2.2.2.2))

private def valid (i : Inst) (c : Cert) : Prop :=
  c.1 = endpoints i ∧ GraphColoring.Verification.ok i.1 i.1 c.1 c.2.1 = true ∧
  i.2.2.1 < i.1 ∧ i.2.2.2.1.length = i.1 ∧
  (∀ e ∈ i.2.1, e.2.2.1 = 2 ∧ e.2.2.2 ≤ 1) ∧
  c.2.2.length = i.1 ∧ MaximumLeafSpanningTree.ascending Prod.fst c.2.2 (i.1, 0, 0, 0, 0) ∧
  (∀ a ∈ c.2.2, localCheck i c.2.2 a) ∧
  ∀ a ∈ c.2.2, ∀ b ∈ c.2.2, a.2.2.1 < i.1 → a.2.2.1 = b.2.2.1 → a.1 = b.1

private theorem edge_info {i : Inst} (hw : CapacitatedSpanningTree.WellFormed i)
    {u v : Fin i.1} {e : Edge} (he : e ∈ i.2.1) (hj : joins e u v) :
    (Graph i).Adj u v ∧ capacity i s(u,v) = e.2.2.1 ∧ edgeLength i s(u,v) = e.2.2.2 := by
  have hm : (e.1, e.2.1) ∈ endpoints i := List.mem_map.mpr ⟨_, he, rfl⟩
  have hne := (hw.1.2 _ hm).2.2.1
  have hs : s(u,v).map Fin.val = s(e.1,e.2.1) := Sym2.eq_iff.mpr hj
  have hfind : entry i s(u,v) = some e := by
    unfold entry
    generalize hf : i.2.1.find? _ = f
    cases f with
    | none => exact False.elim (List.find?_eq_none.mp hf _ he (decide_eq_true hs))
    | some a =>
      have ha := List.mem_of_find?_eq_some hf
      have htest := List.find?_some hf
      have heq : s(u,v).map Fin.val = s(a.1,a.2.1) := of_decide_eq_true htest
      rcases Sym2.eq_iff.mp (hs.symm.trans heq) with h | h
      · exact congrArg some (List.inj_on_of_nodup_map hw.1.1 ha he
          (Prod.ext h.1.symm h.2.symm))
      · exact False.elim ((hw.1.2 _ hm).2.2.2
          (List.mem_map.mpr ⟨_, ha, Prod.ext h.2.symm h.1.symm⟩))
  refine ⟨?_, by simp [capacity, edgeLength, hfind]⟩
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨fun h => hne (h₁.symm.trans ((congrArg Fin.val h).trans h₂)),
      Or.inl (by simpa only [h₁, h₂] using hm)⟩
  · exact ⟨fun h => hne (h₂.symm.trans ((congrArg Fin.val h.symm).trans h₁)),
      Or.inr (by simpa only [h₁, h₂] using hm)⟩

private theorem has_entry {i : Inst} {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, joins e u v := by
  rcases (fromRel_adj _ _ _).mp h with ⟨-, h | h⟩
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, Or.inl (Prod.mk.inj h'.symm)⟩
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, Or.inr (Prod.mk.inj h'.symm).symm⟩

private theorem edge_bounds {i : Inst} (hw : WellFormed i) {e : Sym2 (Fin i.1)}
    (h : e ∈ (Graph i).edgeSet) : capacity i e = 2 ∧ edgeLength i e ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨a, ha, hj⟩ := has_entry h
    obtain ⟨-, hc, hl⟩ := edge_info hw.1 ha hj
    rw [hc, hl]
    exact hw.2.1 _ ha

private theorem unit_sum {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ a ∈ s, f a ≤ 1) :
    ∑ a ∈ s, f a = (s.filter fun a => f a ≠ 0).card := by
  rw [← sum_filter_of_ne (p := fun a => f a ≠ 0) (fun _ _ ha => ha)]
  refine (sum_congr rfl (g := fun _ => (1 : ℕ)) ?_).trans (by simp)
  intro a ha
  obtain ⟨hm, hn⟩ := mem_filter.mp ha
  have := h a hm
  omega

/-- Along a path to the root, each non-root endpoint of any edge has the initial label. -/
private theorem path_label {V : Type} {T : SimpleGraph V} {r : V} (L : V → ℕ × ℕ)
    (h : ∀ u v, T.Adj u v → u ≠ r → v ≠ r → L u = L v) {u y : V}
    (p : T.Walk u r) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) (hy : y ∈ e)
    (hyn : y ≠ r) : L u = L y := by
  induction p with
  | nil => simp at he
  | @cons u v r huv q ih =>
    have hu : u ≠ r := fun huv' => (Walk.cons_isPath_iff _ _ |>.mp hp).2
      (huv' ▸ q.end_mem_support)
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hy with rfl | rfl
      · rfl
      · exact h _ _ huv hu hyn
    · have hv : v ≠ r := by
        intro hv
        have hnil := hp.of_cons.nil_iff_eq.mpr hv
        cases hnil
        simp at he
      exact (h _ _ huv hu hv).trans (ih h hp.of_cons he hyn)

private theorem valid_sound {i : Inst} {c : Cert} (hc : valid i c) :
    WellFormed i ∧ CapacitatedSpanningTreeFeasible i := by
  classical
  obtain ⟨hE, hgc, hr, hlen, hB, hR, hasc, hloc, ht⟩ := hc
  rw [hE] at hgc
  have hw : CapacitatedSpanningTree.WellFormed i :=
    ⟨(GraphColoring.Verification.sound hgc).1, hr, hlen⟩
  obtain ⟨-, hpw, hlt⟩ := MaximumLeafSpanningTree.ascending_iff.mp hasc
  have hcov (v : Fin i.1) : ∃ a ∈ c.2.2, a.1 = v.val := by
    apply (List.mem_map (f := Prod.fst) (l := c.2.2)).mp
    exact MaximumLeafSpanningTree.mem_of_pairwise hpw (by simpa using hlt)
      (by simpa using hR) v.isLt
  choose A hA hk using hcov
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  let L (v : Fin i.1) := (A v).2.2.2
  let d (v : Fin i.1) := (A v).2.1
  let t (v : Fin i.1) := (A v).2.2.1
  let D (v : Fin i.1) := i.2.2.2.1.getD v 0
  have hl (v : Fin i.1) (hv : v ≠ r) := by
    have h := hloc _ (hA v)
    unfold localCheck at h
    rw [hk] at h
    exact h.resolve_left (fun h' => hv (Fin.ext h'))
  have hD (v : Fin i.1) (hv : v ≠ r) :
      D v ≤ 1 ∧ (D v ≠ 0 → v.val ∈ ({(L v).1, (L v).2} : Finset ℕ)) := by
    rcases (hl v hv).1 with h | ⟨h, h'⟩
    · rw [show D v = 0 from h]
      simp
    · rw [show D v = 1 from h]
      simpa [L] using h'
  have hwell : WellFormed i := ⟨hw, hB, fun v hv h =>
    (hD ⟨v, hv⟩ (fun he => h (congrArg Fin.val he))).1⟩
  have parents (v : Fin i.1) : ∃ w : Fin i.1, v ≠ r →
      d w < d v ∧ (Graph i).Adj v w ∧ (w ≠ r → L v = L w) ∧
      (edgeLength i s(v,w) ≠ 0 → t v < i.1 ∧ t v < i.2.2.2.2) := by
    by_cases hv : v = r
    · exact ⟨r, fun h => (h hv).elim⟩
    obtain ⟨b, hb, hd, hlabel, e, he, hj, hpay⟩ := (hl v hv).2
    let w : Fin i.1 := ⟨b.1, hlt b hb⟩
    have hbw : A w = b := List.inj_on_of_nodup_map (hpw.imp ne_of_lt) (hA w) hb (hk w)
    obtain ⟨hadj, -, hel⟩ := edge_info (u := v) (v := w) hw he hj
    refine ⟨w, fun _ => ⟨by simpa only [d, hbw] using hd, hadj, ?_, ?_⟩⟩
    · intro h
      simpa only [L, hbw] using hlabel.resolve_left (fun h' => h (Fin.ext h'))
    · intro h
      exact hpay.resolve_left (fun h' => h (hel.trans h'))
  -- Pick one neighbour of smaller depth per non-root vertex. Any spanning tree works
  -- in this subgraph: the paid vertices cover its charges, and labels agree off the root.
  choose p hpar using parents
  let H := SimpleGraph.fromRel fun v w => v ≠ r ∧ p v = w
  have hconn : H.Connected := by
    have hreach (v : Fin i.1) : H.Reachable v r := by
      induction v using (measure d).wf.induction with
      | h v ih =>
        by_cases hv : v = r
        · rw [hv]
        have hadj : H.Adj v (p v) := (fromRel_adj _ _ _).mpr
          ⟨(hpar v hv).2.1.ne, Or.inl ⟨hv, rfl⟩⟩
        exact hadj.reachable.trans (ih _ (hpar v hv).1)
    let : Nonempty (Fin i.1) := ⟨r⟩
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  obtain ⟨T, hT, htTree⟩ := hconn.exists_isTree_le
  have hsub : T ≤ Graph i := by
    intro u v huv
    rcases (fromRel_adj _ _ _).mp (hT huv) with ⟨-, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact (hpar _ h).2.1
    · exact (hpar _ h).2.1.symm
  have hlabel (u v : Fin i.1) (huv : T.Adj u v) (hu : u ≠ r) (hv : v ≠ r) : L u = L v := by
    rcases (fromRel_adj _ _ _).mp (hT huv) with ⟨-, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact (hpar _ h).2.2.1 hv
    · exact ((hpar _ h).2.2.1 hu).symm
  refine ⟨hwell, hr, T, hsub, htTree, ?_, ?_⟩
  · rw [unit_sum _ _ (fun _ he => (edge_bounds hwell (edgeSet_mono hsub
        (mem_edgeFinset.mp he))).2)]
    let P := univ.filter fun v => t v < i.1 ∧ t v < i.2.2.2.2
    have hcard : P.card ≤ (range i.2.2.2.2).card := by
      apply card_le_card_of_injOn t
      · exact fun _ h => mem_range.mpr (mem_filter.mp h).2.2
      · intro u hu v _ heq
        apply Fin.ext
        rw [← hk u, ← hk v]
        exact ht _ (hA u) _ (hA v) (mem_filter.mp hu).2.1 heq
    rw [card_range] at hcard
    refine le_trans (card_le_card (t := P.image fun v => s(v,p v)) ?_)
      (card_image_le.trans hcard)
    intro e he
    obtain ⟨hmem, hn⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : T.Adj u v := mem_edgeFinset.mp hmem
      rcases (fromRel_adj _ _ _).mp (hT huv) with ⟨-, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, (hpar u h).2.2.2 hn⟩, rfl⟩
      · rw [Sym2.eq_swap] at hn
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (hpar v h).2.2.2 hn⟩, Sym2.eq_swap⟩
  · intro e he
    have hcap := (edge_bounds hwell (edgeSet_mono hsub he)).1
    have hy : ∃ y ∈ e, y ≠ r := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        by_cases h : u = r
        · exact ⟨v, by simp, fun h' => (show T.Adj u v from he).ne (h.trans h'.symm)⟩
        · exact ⟨u, by simp, h⟩
    obtain ⟨y, hy, hy'⟩ := hy
    let S := univ.filter fun u => ∃ q : T.Walk u r, q.IsPath ∧ e ∈ q.edges
    have hnr (u) (hu : u ∈ S) : u ≠ r := by
      rintro rfl
      obtain ⟨q, hq, heq⟩ := (mem_filter.mp hu).2
      cases Walk.isPath_iff_nil.mp hq
      simp at heq
    change ∑ u ∈ S, D u ≤ capacity i e
    rw [hcap, unit_sum S D fun u hu => (hD u (hnr u hu)).1]
    refine le_trans (card_le_card_of_injOn (t := {(L y).1, (L y).2}) Fin.val ?_
      Fin.val_injective.injOn) card_le_two
    intro u hu
    obtain ⟨hu', hpos⟩ := mem_filter.mp hu
    obtain ⟨q, hq, heq⟩ := (mem_filter.mp hu').2
    rw [← path_label L hlabel q hq heq hy hy']
    exact (hD u (hnr u hu')).2 hpos

private theorem two_names {n : ℕ} (r : Fin n) (S : Finset (Fin n)) (h : S.card ≤ 2) :
    ∃ a b : Fin n, ∀ u ∈ S, u = a ∨ u = b := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · by_cases he : S.card = 0
    · exact ⟨r, r, by simp [card_eq_zero.mp he]⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact ⟨a, b, by simp⟩

private theorem rows_exist {i : Inst} (hw : WellFormed i) (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ R : List Row, R.length = i.1 ∧
      MaximumLeafSpanningTree.ascending Prod.fst R (i.1, 0, 0, 0, 0) ∧
      (∀ a ∈ R, localCheck i R a) ∧
      (∀ a ∈ R, ∀ b ∈ R, a.2.2.1 < i.1 → a.2.2.1 = b.2.2.1 → a.1 = b.1) ∧
      (∀ a ∈ R, a.1 ≤ i.1 ∧ a.2.1 ≤ i.1 ∧ a.2.2.1 ≤ i.1 ∧ a.2.2.2.1 ≤ i.1 ∧
        a.2.2.2.2 ≤ i.1) := by
  classical
  obtain ⟨hr, T, hsub, ht, hcost, hcap⟩ := hf
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  choose P hp hu using fun v => ht.existsUnique_path v r
  let d (v : Fin i.1) := (P v).length
  let last (v : Fin i.1) := (P v).penultimate
  have hnext (v : Fin i.1) : ∃ w : Fin i.1, v ≠ r →
      T.Adj v w ∧ d w < d v ∧ (w ≠ r → last v = last w) := by
    cases he : P v with
    | nil => exact ⟨r, fun h => (h rfl).elim⟩
    | @cons _ w _ hv q =>
      have hq := hp v
      rw [he] at hq
      have heq := hu w q hq.of_cons
      refine ⟨w, fun _ => ⟨hv, ?_, ?_⟩⟩
      · simp [d, he, ← heq]
      · intro h
        simp only [last, he, ← heq, Walk.penultimate_cons_of_not_nil hv q
          (Walk.not_nil_of_ne h)]
  choose p hpar using hnext
  -- The demands using a last edge fit in two names; pad unused places arbitrarily.
  let D (v : Fin i.1) := i.2.2.2.1.getD v 0
  have hnames (w : Fin i.1) : ∃ a b : Fin i.1,
      ∀ v, v ≠ r → last v = w → D v ≠ 0 → v = a ∨ v = b := by
    by_cases he : T.Adj w r
    · let S := univ.filter fun v => ∃ q : T.Walk v r, q.IsPath ∧ s(w,r) ∈ q.edges
      have hS : ∑ v ∈ S, D v ≤ 2 :=
        (hcap _ he).trans_eq (edge_bounds hw (e := s(w,r)) (hsub he)).1
      have hcard : (S.filter fun u => D u ≠ 0).card ≤ 2 := by
        rw [← sum_filter_of_ne (p := fun v => D v ≠ 0) (fun _ _ h => h)] at hS
        refine le_trans ?_ hS
        simpa using sum_le_sum (s := S.filter fun v => D v ≠ 0) (f := fun _ => 1)
          (g := D) (fun _ hv => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hv).2)
      obtain ⟨a, b, hab⟩ := two_names r _ hcard
      refine ⟨a, b, fun v h hlast hd => hab v (mem_filter.mpr ⟨?_, hd⟩)⟩
      exact mem_filter.mpr ⟨mem_univ _, P v, hp v, hlast ▸
        Walk.mk_penultimate_end_mem_edges (p := P v) (Walk.not_nil_of_ne h)⟩
    · exact ⟨r, r, fun v h hlast _ => (he (hlast ▸ (P v).adj_penultimate
        (Walk.not_nil_of_ne h))).elim⟩
  choose a b hab using hnames
  let paid := T.edgeFinset.filter fun e => edgeLength i e ≠ 0
  have hpaid : paid.card ≤ i.2.2.2.2 := by
    rwa [unit_sum _ _ (fun _ h => (edge_bounds hw (edgeSet_mono hsub
      (mem_edgeFinset.mp h))).2)] at hcost
  have hsmall : paid.card ≤ i.1 := by
    have h := ht.card_edgeFinset
    rw [Fintype.card_fin] at h
    exact (card_filter_le _ _).trans (by omega)
  let edge (v : Fin i.1) := s(v,p v)
  let t (v : Fin i.1) := if h : v ≠ r ∧ edge v ∈ paid then
      (paid.equivFin ⟨edge v, h.2⟩).val else i.1
  let A (v : Fin i.1) : Row := (v.val, d v, t v, (a (last v)).val, (b (last v)).val)
  let R := List.ofFn A
  have hkeys : R.map Prod.fst = List.range i.1 := by
    apply List.ext_getElem <;> simp [R, A]
  refine ⟨R, List.length_ofFn, MaximumLeafSpanningTree.ascending_iff.mpr ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro h
    have : R.length = i.1 := List.length_ofFn
    rw [h, List.length_nil] at this
    omega
  · rw [hkeys]
    exact List.pairwise_lt_range
  · intro x hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
    exact v.isLt
  · intro x hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
    by_cases hv : v = r
    · exact Or.inl (congrArg Fin.val hv)
    obtain ⟨hadj, hd, hl⟩ := hpar v hv
    obtain ⟨e, he, hj⟩ := has_entry (hsub hadj)
    refine Or.inr ⟨?_, A (p v), List.mem_ofFn.mpr ⟨_, rfl⟩, hd, ?_, e, he, hj, ?_⟩
    · by_cases h : D v = 0
      · exact Or.inl h
      have hle : D v ≤ 1 := hw.2.2 v v.isLt (fun h => hv (Fin.ext h))
      exact Or.inr ⟨show D v = 1 by omega,
        (hab _ v hv rfl h).imp (congrArg Fin.val) (congrArg Fin.val)⟩
    · by_cases h : p v = r
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (by simp only [A, hl h])
    · by_cases h : e.2.2.2 = 0
      · exact Or.inl h
      have hm : edge v ∈ paid := mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,
        fun heq => h ((edge_info hw.1 he hj).2.2.symm.trans heq)⟩
      have hlt : t v < paid.card := by
        unfold t
        rw [dite_eq_left ⟨hv, hm⟩]
        exact Fin.isLt _
      exact Or.inr ⟨hlt.trans_le hsmall, hlt.trans_le hpaid⟩
  · intro x hx y hy
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hy
    change t u < i.1 → t u = t v → u.val = v.val
    intro h he
    have h' : t v < i.1 := he ▸ h
    unfold t at h he h'
    split at he <;> rename_i h₁
    · split at he <;> rename_i h₂
      · have he' : edge u = edge v := congrArg Subtype.val
          (paid.equivFin.injective (Fin.ext he))
        rcases Sym2.eq_iff.mp he' with h | ⟨h₃, h₄⟩
        · exact congrArg Fin.val h.1
        have hu' := (hpar u h₁.1).2.1
        have hv' := (hpar v h₂.1).2.1
        rw [h₄] at hu'
        rw [← h₃] at hv'
        exact (lt_asymm hu' hv').elim
      · simp [h₂] at h'
    · simp [h₁] at h
  · intro x hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨v.isLt.le, ?_, ?_, (a _).isLt.le, (b _).isLt.le⟩
    · simpa [A, d] using (hp v).length_lt.le
    · change t v ≤ i.1
      unfold t
      split
      · exact (Fin.isLt _).le.trans hsmall
      · exact le_rfl

private theorem valid_complete {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨R, hR, hasc, hloc, ht, hsmall⟩ := rows_exist hw hf
  have hcol : GraphColoring.GraphColoringFeasible (i.1, endpoints i, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph i.1 (endpoints i)).colorable_of_fintype
  obtain ⟨C, hC, hlen, hbd⟩ := GraphColoring.Verification.complete hw.1.1 hcol
  refine ⟨(endpoints i, C, R), ⟨rfl, hC, hw.1.2.1, hw.1.2.2, hw.2.1, hR, hasc, hloc, ht⟩, ?_⟩
  have hE : (endpoints i).length ≤ x.length := by
    rw [endpoints, List.length_map]
    exact decoded_middle_list_length_le hx
  have hn : i.1 ≤ x.length := by
    rw [← hw.1.2.2]
    exact (decoded_middle_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have he := GraphColoring.Verification.witness_length_le (endpoints i) i.1 fun e h =>
    ⟨(hw.1.1.2 _ h).1, (hw.1.1.2 _ h).2.1⟩
  have hc := GraphColoring.Verification.witness_length_le C _ hbd
  rw [hlen] at hc
  have hr : (bitEncode R).length ≤ R.length * (2 * (9 * i.1 + 4) + 1) := by
    apply length_bitEncode_list_le
    rintro ⟨v, d, t, a, b⟩ h
    obtain ⟨hv, hd, ht, ha, hb⟩ := hsmall _ h
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := (size_le_self v).trans hv
    have := (size_le_self d).trans hd
    have := (size_le_self t).trans ht
    have := (size_le_self a).trans ha
    have := (size_le_self b).trans hb
    omega
  rw [hR] at hr
  simp only [length_bitEncode_prod]
  have h₁ := Nat.mul_le_mul hE (show 6 * i.1 + 3 ≤ 6 * x.length + 3 by omega)
  have h₂ := Nat.mul_le_mul hE (show 6 * (2 * (endpoints i).length) + 3 ≤
    6 * (2 * x.length) + 3 by omega)
  have h₃ := Nat.mul_le_mul hn (show 2 * (9 * i.1 + 4) + 1 ≤ 2 * (9 * x.length + 4) + 1 by omega)
  linarith [he.trans h₁, hc.trans h₂, hr.trans h₃, Nat.zero_le (x.length ^ 2)]

/-! ### Polynomial checks on decoded data

A reader produces a raw encoding, not necessarily the canonical one. This allows projections,
lookups and loops to use the input frames directly, even with noncanonical natural numbers.
-/

open DecodedInputTests (Reads Checks mem_NP_of_checks)

private abbrev Input := Inst × Cert

private theorem checkLocal : Checks fun z : Input × Row => localCheck z.1.1 z.1.2.2.2 z.2 := by
  have x := Reads.self (α := Input × Row)
  have i := x.fst.fst
  have a := x.snd
  have D := Decoded.Readable.get i.snd.snd.snd.fst a.fst 0
  unfold localCheck
  apply Checks.or (Checks.eq a.fst i.snd.snd.fst)
  apply Checks.and
  · exact (Checks.eq D (.const 0)).or ((Checks.eq D (.const 1)).and
      ((Checks.eq a.fst a.snd.snd.snd.fst).or (Checks.eq a.fst a.snd.snd.snd.snd)))
  apply Checks.any x.fst.snd.snd.snd
  have b := (Reads.self (α := (Input × Row) × Row)).snd
  apply Checks.and (Checks.lt b.snd.fst a.snd.fst.lift)
  apply Checks.and
  · simp only [Prod.ext_iff]
    exact (Checks.eq b.fst i.snd.snd.fst.lift).or
      ((Checks.eq a.snd.snd.snd.fst.lift b.snd.snd.snd.fst).and
        (Checks.eq a.snd.snd.snd.snd.lift b.snd.snd.snd.snd))
  apply Checks.any i.snd.fst.lift
  have e := (Reads.self (α := ((Input × Row) × Row) × Edge)).snd
  have u := (a.fst.lift (γ := Row)).lift (γ := Edge)
  have v := b.fst.lift (γ := Edge)
  have slot := (a.snd.snd.fst.lift (γ := Row)).lift (γ := Edge)
  exact (((Checks.eq u e.fst).and (Checks.eq v e.snd.fst)).or
    ((Checks.eq u e.snd.fst).and (Checks.eq v e.fst))).and
    ((Checks.eq e.snd.snd.snd (.const 0)).or ((Checks.lt slot i.fst.lift.lift).and
      (Checks.lt slot i.snd.snd.snd.snd.lift.lift)))

private theorem checkEndpoints : Checks fun z : Input => z.2.1 = endpoints z.1 := by
  have x := Reads.self (α := Input)
  have y := (Reads.self (α := Input × (ℕ × ℕ) × Edge)).snd
  simp only [endpoints, ← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
  refine BusRouting.Reads.zip x.snd.fst x.fst.snd.fst (p := fun _ p e => p = (e.1, e.2.1)) ?_
  simp only [Prod.ext_iff]
  exact (Checks.eq y.fst.fst y.snd.fst).and (Checks.eq y.fst.snd y.snd.snd.fst)

private theorem checkSlots : Checks fun z : (Input × Row) × Row =>
    z.1.2.2.2.1 < z.1.1.1.1 → z.1.2.2.2.1 = z.2.2.2.1 → z.1.2.1 = z.2.1 := by
  have x := Reads.self (α := (Input × Row) × Row)
  have a := x.fst.snd
  have b := x.snd
  exact (Checks.lt a.snd.snd.fst x.fst.fst.fst.fst).imp
    ((Checks.eq a.snd.snd.fst b.snd.snd.fst).imp (Checks.eq a.fst b.fst))

private theorem checkValid : Checks fun z : Input => valid z.1 z.2 := by
  have x := Reads.self (α := Input)
  have i := x.fst
  have c := x.snd
  have R := c.snd.snd
  unfold valid
  apply Checks.and checkEndpoints
  apply Checks.and (Checks.colour i.fst c.fst c.snd.fst)
  apply Checks.and (Checks.lt i.snd.snd.fst i.fst)
  apply Checks.and (Checks.lengthEq i.snd.snd.snd.fst i.fst)
  apply Checks.and
  · apply Checks.all i.snd.fst
    have e := (Reads.self (α := Input × Edge)).snd
    exact (Checks.eq e.snd.snd.fst (.const 2)).and (Decoded.Test.le e.snd.snd.snd (.const 1))
  apply Checks.and (Checks.lengthEq R i.fst)
  apply Checks.and (Checks.ordered (d := (0, 0, 0, 0)) R i.fst)
  apply Checks.and (Checks.all R checkLocal)
  apply Checks.all R
  exact Checks.all R.lift checkSlots

/-- **CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTreeCapacityTwo_mem_NP :
    capacitatedSpanningTreeCapacityTwoDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_prod hn (polyDecodable_prod hn hp)
  have hi : PolyDecodable Inst := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list he) (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list hn) hn)))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_list (polyDecodable_prod hn he)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CapacitatedSpanningTreeFeasible i)
    hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkValid (fun _ _ h => valid_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [capacitatedSpanningTreeCapacityTwoDec, hx]
  · obtain ⟨c, hv, hl⟩ := valid_complete hx hg.1 hg.2
    exact ⟨c, hv, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwo
