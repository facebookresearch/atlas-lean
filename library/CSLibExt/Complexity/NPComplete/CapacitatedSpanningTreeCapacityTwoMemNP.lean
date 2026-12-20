/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwoDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open CapacitatedSpanningTree hiding WellFormed
open Finset SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop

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
    apply MaximumLeafSpanningTree.length_encode_list_le
    rintro ⟨v, d, t, a, b⟩ h
    obtain ⟨hv, hd, ht, ha, hb⟩ := hsmall _ h
    have hs (m : ℕ) (hm : m ≤ i.1) : m.size ≤ i.1 :=
      Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
    change (delimit (bitEncode v) ++ (delimit (bitEncode d) ++ (delimit (bitEncode t) ++
      (delimit (bitEncode a) ++ bitEncode b)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hs v hv
    have := hs d hd
    have := hs t ht
    have := hs a ha
    have := hs b hb
    omega
  rw [hR] at hr
  change (delimit (bitEncode (endpoints i)) ++ (delimit (bitEncode C) ++ bitEncode R)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit]
  have h₁ := Nat.mul_le_mul hE (show 6 * i.1 + 3 ≤ 6 * x.length + 3 by omega)
  have h₂ := Nat.mul_le_mul hE (show 6 * (2 * (endpoints i).length) + 3 ≤
    6 * (2 * x.length) + 3 by omega)
  have h₃ := Nat.mul_le_mul hn (show 2 * (9 * i.1 + 4) + 1 ≤ 2 * (9 * x.length + 4) + 1 by omega)
  linarith [he.trans h₁, hc.trans h₂, hr.trans h₃, Nat.zero_le (x.length ^ 2)]

/-! ### Polynomial checks on decoded data

A reader produces a raw encoding, not necessarily the canonical one. This allows projections,
lookups and loops to use the input frames directly, even with noncanonical natural numbers.
-/

private abbrev Bits := List Bool

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem Reads.input : Reads (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

private theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

private theorem decode_pack {x y : Bits} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hx, hy]

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, polyPack hp hq, fun x a hx => decode_pack (h x a hx) (h' x a hx)⟩

private theorem Checks.and {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun a => P a ∧ Q a := by
  obtain ⟨_, hp, h⟩ := hp
  obtain ⟨_, hq, h'⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun x a hx => by rw [Bool.and_eq_true, h x a hx, h' x a hx]⟩

private theorem Checks.not {P : α → Prop} (hp : Checks P) : Checks fun a => ¬P a := by
  obtain ⟨_, hp, h⟩ := hp
  exact ⟨_, polyNotB hp, fun x a hx => by simp [← h x a hx]⟩

private theorem Checks.or {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun a => P a ∨ Q a := by
  obtain ⟨_, hp, h⟩ := hp
  obtain ⟨_, hq, h'⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun x a hx => by rw [Bool.or_eq_true, h x a hx, h' x a hx]⟩

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, polyNatEq hp hq, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (h' x a hx)]⟩

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a < g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, polyNatLt hp hq, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (h' x a hx)]⟩

private theorem Reads.count {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => (f a).length = g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, polyFrameCountEq hq hp, fun x a hx => by
    rw [frameCountEq_decode (h x a hx), decide_eq_true_eq, Option.some.inj (h' x a hx)]⟩

private theorem Reads.lookup {f : α → List ℕ} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a).getD (g a) 0 := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  refine ⟨_, polyIte (polyFrameLt hq hp) (polyFrameAt hq hp) (polyConst []), fun x a hx => ?_⟩
  dsimp only
  rw [frameLt_decode (h x a hx), ← Option.some.inj (h' x a hx)]
  by_cases hl : decodeNat (q x) < (f a).length
  · simpa only [hl, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hl] using
      frameAt_decode (h x a hx) hl
  · rw [List.getD_eq_default _ _ (not_lt.mp hl), ite_eq_right (by simp [hl])]
    rfl

private theorem Reads.all {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun a => ∀ b ∈ f a, P a b := by
  classical
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hp
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c b => q (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hq) hid hg, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (h x a hx) ?_]
  · simp
  · intro y b hy
    exact Bool.eq_iff_iff.mpr ((h' _ _ (decode_pack hx hy)).trans (by simp))

private theorem Reads.any {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun a => ∃ b ∈ f a, P a b := by
  classical
  simpa only [not_forall, exists_prop, not_not] using (hf.all (P := fun a b => ¬P a b) hp.not).not

private theorem Reads.zip {f : α → List β} {g : α → List γ} {P : β → γ → Prop}
    (hf : Reads f) (hg : Reads g) (hp : Checks fun z : β × γ => P z.1 z.2) :
    Checks fun a => List.Forall₂ P (f a) (g a) := by
  classical
  obtain ⟨_, hf, h⟩ := hf
  obtain ⟨_, hg, h'⟩ := hg
  obtain ⟨q, hq, hq'⟩ := hp
  refine ⟨_, polyAll2 (P := fun _ b c => q (delimit b ++ c))
    ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp hq)
    (polyConst []) hf hg, fun x a hx => ?_⟩
  rw [all2_decode (Q := fun b c => decide (P b c)) (h x a hx) (h' x a hx) ?_]
  · simp [List.forall₂_iff_zip, Prod.forall]
  · intro b c u v hb hc
    exact Bool.eq_iff_iff.mpr ((hq' _ _ (decode_pack hb hc)).trans (by simp))

/-- Read successive rows, with a final sentinel in place of the missing successor. -/
private theorem Reads.successors {f : α → List β} {g : α → β} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a).tail ++ [g a] := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  refine ⟨_, StreamScan.polyAppend (hp.comp polyAfterFrame) (hq.comp StreamScan.polyDelimit),
    fun x a hx => ?_⟩
  have hlist := h x a hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hlist
  have he : p x = (bs.map delimit).flatten := blocks_decode_sound hb
  have htail : bitDecode (α := List β) (afterFrame (p x)) = some (f a).tail := by
    rw [he] at hlist ⊢
    cases bs with
    | nil =>
      have hz : [] = f a := Option.some.inj hlist
      rw [← hz]
      rfl
    | cons b bs =>
      rw [List.map_cons, List.flatten_cons, decode_list_delimit] at hlist
      rw [List.map_cons, List.flatten_cons, afterFrame_delimit]
      obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hlist
      obtain ⟨cs, hcs, heq⟩ := Option.map_eq_some_iff.mp hc
      rw [← heq]
      exact hcs
  obtain ⟨ts, ht, ht'⟩ := Option.bind_eq_some_iff.mp htail
  have he' : afterFrame (p x) = (ts.map delimit).flatten := blocks_decode_sound ht
  change bitDecode (afterFrame (p x) ++ delimit (q x)) = some ((f a).tail ++ [g a])
  rw [he']
  have hjoin : (ts.map delimit).flatten ++ delimit (q x) =
      ((ts ++ [q x]).map delimit).flatten := by simp
  rw [hjoin]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp ht') (.cons (h' x a hx) .nil))

private theorem Reads.sorted {f : α → List Row} {n : α → ℕ} (hf : Reads f) (hn : Reads n) :
    Checks fun a => MaximumLeafSpanningTree.ascending Prod.fst (f a) (n a, 0, 0, 0, 0) = true := by
  have h := hf.zip (hf.successors (hn.pair (Reads.const (0, 0, 0, 0))))
    (P := fun x y => x.1 < y.1)
    ((Reads.input (α := Row × Row)).left.left.lt Reads.input.right.left)
  simpa [MaximumLeafSpanningTree.ascending, List.forall₂_iff_zip, Prod.forall] using h

private theorem Reads.graph {n : α → ℕ} {e c : α → List (ℕ × ℕ)}
    (hn : Reads n) (he : Reads e) (hc : Reads c) :
    Checks fun a => GraphColoring.Verification.ok (n a) (n a) (e a) (c a) = true := by
  obtain ⟨_, hp, h⟩ := hn.pair (he.pair hn)
  obtain ⟨_, hq, h'⟩ := hc
  refine ⟨_, (StreamScan.polyPair hp hq).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun x a hx => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, h x a hx, h' x a hx]

end

private abbrev Input := Inst × Cert

private theorem checkLocal : Checks fun z : Input × Row => localCheck z.1.1 z.1.2.2.2 z.2 := by
  have x := Reads.input (α := Input × Row)
  have i := x.left.left
  have a := x.right
  have D := i.right.right.right.left.lookup a.left
  unfold localCheck
  refine Checks.or (a.left.eq i.right.right.left) (Checks.and ?_ (x.left.right.right.right.any ?_))
  · exact (D.eq (.const 0)).or ((D.eq (.const 1)).and
      ((a.left.eq a.right.right.right.left).or (a.left.eq a.right.right.right.right)))
  have y := Reads.input (α := (Input × Row) × Row)
  have u := y.left.right
  have v := y.right
  have j := y.left.left.left
  refine Checks.and (v.right.left.lt u.right.left) (Checks.and ?_ (j.right.left.any ?_))
  · simp only [Prod.ext_iff]
    exact (v.left.eq j.right.right.left).or
      ((u.right.right.right.left.eq v.right.right.right.left).and
        (u.right.right.right.right.eq v.right.right.right.right))
  have z := Reads.input (α := ((Input × Row) × Row) × Edge)
  have U := z.left.left.right
  have V := z.left.right
  have I := z.left.left.left.left
  have e := z.right
  exact (((U.left.eq e.left).and (V.left.eq e.right.left)).or
    ((U.left.eq e.right.left).and (V.left.eq e.left))).and
    ((e.right.right.right.eq (.const 0)).or ((U.right.right.left.lt I.left).and
      (U.right.right.left.lt I.right.right.right.right)))

private theorem checkEndpoints : Checks fun z : Input => z.2.1 = endpoints z.1 := by
  have x := Reads.input (α := Input)
  have y := Reads.input (α := (ℕ × ℕ) × Edge)
  have h := x.right.left.zip x.left.right.left (P := fun p e => p = (e.1, e.2.1)) (by
    simp only [Prod.ext_iff]
    exact (y.left.left.eq y.right.left).and (y.left.right.eq y.right.right.left))
  simpa only [endpoints, ← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff] using h

private theorem checkSlots : Checks fun z : (Input × Row) × Row =>
    z.1.2.2.2.1 < z.1.1.1.1 → z.1.2.2.2.1 = z.2.2.2.1 → z.1.2.1 = z.2.1 := by
  have x := Reads.input (α := (Input × Row) × Row)
  have a := x.left.right
  have b := x.right
  simp only [imp_iff_not_or]
  exact (a.right.right.left.lt x.left.left.left.left).not.or
    ((a.right.right.left.eq b.right.right.left).not.or (a.left.eq b.left))

private theorem checkValid : Checks fun z : Input => valid z.1 z.2 := by
  have x := Reads.input (α := Input)
  have i := x.left
  have c := x.right
  have R := c.right.right
  unfold valid
  refine checkEndpoints.and ((i.left.graph c.left c.right.left).and
    ((i.right.right.left.lt i.left).and ((i.right.right.right.left.count i.left).and
      ((i.right.left.all ?_).and ((R.count i.left).and ((R.sorted i.left).and
        ((R.all checkLocal).and (R.all ?_))))))))
  · have e := (Reads.input (α := Input × Edge)).right
    simp only [← not_lt]
    exact (e.right.right.left.eq (.const 2)).and ((Reads.const 1).lt e.right.right.right).not
  · exact (Reads.input (α := Input × Row)).left.right.right.right.all checkSlots

private theorem verify_exists : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨g, hg, h⟩ := checkValid
  let test (x w : Bits) := (bitDecode (α := Inst) x).isSome &&
    (bitDecode (α := Cert) w).isSome && g (delimit x ++ w)
  refine ⟨fun q => test q.1 q.2, ?_, ?_⟩
  · have hn := polyDecodable_nat
    have hp := polyDecodable_prod hn hn
    have he := polyDecodable_prod hn (polyDecodable_prod hn hp)
    have hi : PolyDecodable Inst := polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list he) (polyDecodable_prod hn
        (polyDecodable_prod (polyDecodable_list hn) hn)))
    have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hp)
      (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_list (polyDecodable_prod hn he)))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have ht := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hg)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw ht ?_
    rintro ⟨x, w⟩
    have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    rw [henc]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, test]
  · intro x w
    cases hx : bitDecode (α := Inst) x with
    | none => simp [test, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [test, hw]
      | some c => simp [test, hx, hw, h _ _ (decode_pack hx hw)]

/-- **CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTreeCapacityTwo_mem_NP :
    capacitatedSpanningTreeCapacityTwoDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verify_exists
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [capacitatedSpanningTreeCapacityTwoDec, hx, hv]
  | some i =>
    simp only [capacitatedSpanningTreeCapacityTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := valid_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hvalid⟩ := (hv x w).mp h
      exact Option.some.inj (hj.symm.trans hx) ▸ valid_sound hvalid

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwo
