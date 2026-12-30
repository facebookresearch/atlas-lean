/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CountryRoadDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedReads
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# COUNTRY ROAD belongs to NP

The certificate lists the support of a closed walk, including the repeated endpoint,
and gives a depth for each cell. Within each region all cells except a single root must
have a neighbour of smaller depth in that region. The verifier counts entries and clue
cells at arrival positions, including the closing step. It checks that the walk visits
every region and covers every edge between distinct regions at one or both endpoints.
-/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolynomialEncoding.DecodedReads
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

namespace MetaMathlibExt.Complexity.NPComplete.CountryRoad

private abbrev Inst := CountryRoadInstance
private abbrev Pt := ℕ × ℕ
private abbrev Matrix := List (List ℕ)
private abbrev Cert := List Pt × Matrix
private abbrev Bits := List Bool

private def coord {i : Inst} (x : Cell i) : Pt := (x.1.val, x.2.val)

private theorem coord_inj {i : Inst} : Function.Injective (coord (i := i)) := by
  intro x y h
  simpa [coord, Prod.ext_iff, Fin.ext_iff] using h

private def atPt (m : Matrix) (x : Pt) : ℕ := (m.getD x.1 []).getD x.2 0

private def Next (x y : Pt) : Prop :=
  ((x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ x.2 = y.2) ∨
  ((x.2 + 1 = y.2 ∨ y.2 + 1 = x.2) ∧ x.1 = y.1)

private theorem next_iff {i : Inst} (x y : Cell i) :
    Next (coord x) (coord y) ↔ (Grid i).Adj x y := by
  simp only [Next, coord, Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private def Every (i : Inst) (P : Pt → Prop) : Prop := ∀ x : Cell i, P (coord x)
private def SomeCell (i : Inst) (P : Pt → Prop) : Prop := ∃ x : Cell i, P (coord x)

private def Shape (i : Inst) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i.1, row.length = cols i) ∧
    ∀ row ∈ i.1, ∀ k ∈ row, k < regionCount i

private def Rooted (i : Inst) (D : Matrix) (k : ℕ) : Prop :=
  SomeCell i fun s => atPt i.1 s = k ∧ Every i fun x => atPt i.1 x = k →
    x = s ∨ SomeCell i fun y => atPt i.1 y = k ∧ Next x y ∧ atPt D y < atPt D x

open Classical in
private noncomputable def tally (n : ℕ) (P : ℕ → Prop) : ℕ :=
  ((List.range n).filter fun j => decide (P j)).length

private def Closed (L : List Pt) : Prop :=
  ∀ j < L.length, j + 1 = L.length → L.getD 0 (0, 0) = L.getD j (0, 0)

private def Loop (i : Inst) (L : List Pt) : Prop :=
  (∀ p ∈ L, p.1 < rows i ∧ p.2 < cols i) ∧ 3 < L.length ∧ Closed L ∧
    L.IsChain Next ∧ L.tail.Nodup

private def Rules (i : Inst) (L : List Pt) : Prop :=
  (∀ k < regionCount i, ∃ p ∈ L, atPt i.1 p = k) ∧
  (∀ k < regionCount i, (tally L.tail.length fun j =>
    atPt i.1 (L.getD (j + 1) (0, 0)) = k ∧ atPt i.1 (L.getD j (0, 0)) ≠ k) ≤ 1) ∧
  (∀ k < regionCount i, clue i k ≠ 0 →
    (tally L.tail.length fun j => atPt i.1 (L.getD (j + 1) (0, 0)) = k) + 1 = clue i k) ∧
  Every i fun x => Every i fun y => Next x y → atPt i.1 x ≠ atPt i.1 y → x ∈ L ∨ y ∈ L

private def Accept (i : Inst) (C : Cert) : Prop :=
  Shape i ∧ (∀ k < regionCount i, Rooted i C.2 k) ∧ Loop i C.1 ∧ Rules i C.1

/-! ### Region connectivity -/

private theorem rooted_iff {i : Inst} {D : Matrix} {k : ℕ} :
    Rooted i D k ↔ ∃ s : Cell i, region i s = k ∧ ∀ x : Cell i, region i x = k →
      x = s ∨ ∃ y : Cell i, region i y = k ∧ (Grid i).Adj x y ∧
        atPt D (coord y) < atPt D (coord x) := by
  simp only [Rooted, Every, SomeCell, coord_inj.eq_iff, next_iff]
  rfl

private theorem connected_of_rooted {i : Inst} {D : Matrix} {k : ℕ} (h : Rooted i D k) :
    ((Grid i).induce {x | region i x = k}).Connected := by
  obtain ⟨s, hs, step⟩ := rooted_iff.mp h
  let S := {x : Cell i | region i x = k}
  let G := (Grid i).induce S
  let r : S := ⟨s, hs⟩
  have reach (x : S) : G.Reachable x r := by
    induction x using WellFounded.induction (measure (fun z : S => atPt D (coord z.val))).wf with
    | h x ih =>
      rcases step x x.property with he | ⟨y, hy, hadj, hd⟩
      · rw [show x = r from Subtype.ext he]
      · exact (show G.Adj x ⟨y, hy⟩ from hadj).reachable.trans (ih ⟨y, hy⟩ hd)
  exact { preconnected := fun x y => (reach x).trans (reach y).symm, nonempty := ⟨r⟩ }

private def table (i : Inst) (d : Cell i → ℕ) : Matrix :=
  List.ofFn fun r => List.ofFn fun c => d (r, c)

private theorem lookup_table {i : Inst} (d : Cell i → ℕ) (x : Cell i) :
    atPt (table i d) (coord x) = d x := by
  simp [table, atPt, coord, List.getD_eq_getElem?_getD, x.1.isLt, x.2.isLt]

private theorem depths {i : Inst} (hw : WellFormed i) :
    ∃ d : Cell i → ℕ, (∀ x, d x ≤ rows i * cols i) ∧
      ∀ k < regionCount i, Rooted i (table i d) k := by
  classical
  let S := fun k => {x : Cell i | region i x = k}
  let G := fun k => (Grid i).induce (S k)
  have hc : ∀ k, k < regionCount i → (G k).Connected := hw.2.2.2.2
  let r := fun k hk => Classical.choice (hc k hk).nonempty
  let d (x : Cell i) := if h : region i x < regionCount i then
    (G (region i x)).dist (r _ h) ⟨x, rfl⟩ else 0
  have hd (k : ℕ) (hk : k < regionCount i) (x : Cell i) (hx : region i x = k) :
      d x = (G k).dist (r k hk) ⟨x, hx⟩ := by
    subst k
    simp only [d, dite_eq_left hk]
  refine ⟨d, fun x => ?_, fun k hk => rooted_iff.mpr ?_⟩
  · by_cases h : region i x < regionCount i
    · rw [hd _ h x rfl]
      obtain ⟨p, hp, he⟩ := (hc _ h).exists_path_of_dist (r _ h) ⟨x, rfl⟩
      rw [← he]
      apply hp.length_lt.le.trans
      exact (Fintype.card_le_of_injective (fun z : S (region i x) => z.val)
        Subtype.val_injective).trans (by simp [Cell])
    · simp [d, h]
  · refine ⟨r k hk, (r k hk).property, fun x hx => ?_⟩
    by_cases he : x = (r k hk).val
    · exact .inl he
    obtain ⟨y, ha, hy⟩ := SimpleGraph.exists_parent (hc k hk) (s := r k hk)
      (v := ⟨x, hx⟩) (fun e => he (congrArg Subtype.val e))
    refine .inr ⟨y, y.property, ha, ?_⟩
    rw [lookup_table, lookup_table, hd k hk _ y.property, hd k hk _ hx, ← hy]
    exact Nat.lt_succ_self _

/-! ### The cycle and the puzzle rules -/

private theorem closed_iff {L : List Pt} (hne : L ≠ []) :
    Closed L ↔ L.head hne = L.getLast hne := by
  have hp := List.length_pos_iff.mpr hne
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
  constructor
  · intro h
    simpa only [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _
      (show L.length - 1 < L.length by omega)] using h (L.length - 1) (by omega) (by omega)
  · intro h j hj he
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hj]
    simpa only [show L.length - 1 = j by omega] using h

private theorem loop_iff {i : Inst} {L : List Pt} : Loop i L ↔
    ∃ u, ∃ c : (Grid i).Walk u u, c.IsCycle ∧ L = c.support.map coord := by
  constructor
  · rintro ⟨hb, hl, he, ha, hn⟩
    let l : List (Cell i) := L.attach.map fun p : {p // p ∈ L} =>
      (⟨p.val.1, (hb p.val p.property).1⟩, ⟨p.val.2, (hb p.val p.property).2⟩)
    have hm : l.map coord = L := by
      simp only [l, List.map_map]
      exact (List.attach_map_val (l := L) (f := id)).trans (List.map_id _)
    rw [← hm] at hl he ha hn ⊢
    rw [List.length_map] at hl
    have hne : l ≠ [] := List.length_pos_iff.mp (by omega)
    rw [closed_iff (by simpa), List.head_map, List.getLast_map, coord_inj.eq_iff] at he
    rw [List.isChain_map] at ha
    simp only [next_iff] at ha
    let c : (Grid i).Walk (l.head hne) (l.head hne) :=
      (SimpleGraph.Walk.ofSupport l hne ha).copy rfl he.symm
    have hs : c.support = l := by simp [c]
    have hlen := c.length_support
    rw [hs] at hlen
    refine ⟨_, c, ?_, by rw [hs]⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def,
      c.support_tail_of_not_nil (by rw [SimpleGraph.Walk.not_nil_iff_lt_length]; omega), hs]
    rw [← List.map_tail] at hn
    exact ⟨hn.of_map _, by omega⟩
  · rintro ⟨u, c, hc, rfl⟩
    refine ⟨?_, ?_, (closed_iff (by simp)).mpr ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨x.1.isLt, x.2.isLt⟩
    · rw [List.length_map, c.length_support]
      exact Nat.succ_le_succ hc.three_le_length
    · rw [List.head_map, List.getLast_map, c.head_support, c.getLast_support]
    · rw [List.isChain_map]
      simpa only [next_iff] using c.isChain_adj_support
    · rw [← List.map_tail]
      exact hc.support_nodup.map coord_inj

private theorem tally_eq {α : Type} (l : List α) (f : α → Bool) (P : ℕ → Prop)
    (h : ∀ j (hj : j < l.length), P j ↔ f l[j] = true) :
    tally l.length P = (l.filter f).length := by
  classical
  have hm : (List.range l.length).map (fun j => decide (P j)) = l.map f := by
    refine List.ext_getElem (by simp) fun j _ hj => ?_
    simp [h j (by simpa using hj)]
  have e := congrArg (fun b : List Bool => (b.filter id).length) hm
  simpa only [tally, List.filter_map, List.length_map, Function.id_comp] using e

private theorem rules_iff {i : Inst} {u : Cell i} {c : (Grid i).Walk u u} (hc : c.IsCycle) :
    Rules i (c.support.map coord) ↔ Solves i c := by
  have hent (k : ℕ) : (tally (c.support.map coord).tail.length fun j =>
      atPt i.1 ((c.support.map coord).getD (j + 1) (0, 0)) = k ∧
        atPt i.1 ((c.support.map coord).getD j (0, 0)) ≠ k) =
      (c.darts.filter fun d => region i d.snd = k ∧ region i d.fst ≠ k).length := by
    rw [show (c.support.map coord).tail.length = c.darts.length by simp]
    apply tally_eq
    intro j hj
    have hj' : j + 1 < c.support.length := by simpa using hj
    have hf : c.support[j] = c.darts[j].fst := by simp
    have hs : c.support[j + 1] = c.darts[j].snd := by simp
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _
      (by simpa using Nat.lt_of_succ_lt hj'), List.getElem_map, List.getElem_map, hf, hs,
      decide_eq_true_eq]
    rfl
  have hnum (k : ℕ) : (tally (c.support.map coord).tail.length fun j =>
      atPt i.1 ((c.support.map coord).getD (j + 1) (0, 0)) = k) =
      (Finset.univ.filter fun x => region i x = k ∧ x ∈ c.support).card := by
    rw [show (c.support.map coord).tail.length = c.support.tail.length by simp]
    let f := fun x => decide (region i x = k)
    refine (tally_eq c.support.tail f _ ?_).trans ?_
    · intro j hj
      rw [List.getD_eq_getElem _ _ (by simp at hj ⊢; omega), List.getElem_map,
        List.getElem_tail]
      exact (decide_eq_true_iff).symm
    · rw [← List.toFinset_card_of_nodup (hc.support_nodup.filter f), List.toFinset_filter]
      congr 1
      ext x
      have hm : x ∈ c.support ↔ x ∈ c.support.tail := by
        rw [← c.cons_tail_support, List.tail_cons, List.mem_cons]
        exact or_iff_right_of_imp (fun h => h.symm ▸ c.end_mem_tail_support hc.not_nil)
      simp [f, hm, and_comm]
  simp only [Rules, Solves, hent, hnum, Every, next_iff, List.mem_map_of_injective coord_inj]
  simp only [List.mem_map, exists_exists_and_eq_and, atPt, coord, region]

/-! ### Certificate length -/

open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph (length_encode_list_le) in
private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {u : Cell i} {c : (Grid i).Walk u u} (hc : c.IsCycle) (d : Cell i → ℕ)
    (hd : ∀ p, d p ≤ rows i * cols i) :
    (bitEncode (c.support.map coord, table i d)).length ≤ 20 * (x.length + 1) ^ 4 := by
  have hr : rows i ≤ x.length := decoded_fst_list_length_le hx
  have hcol : cols i ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (decode_pair_fields hx).1
    have h₁ := length_frames x
    refine le_trans ?_ (h.trans (by omega))
    unfold cols
    cases i.1 <;> simp
  have ha := Nat.mul_le_mul hr hcol
  have hL : (c.support.map coord).length ≤ x.length * x.length + 1 := by
    rw [List.length_map, c.length_support]
    exact Nat.succ_le_succ (hc.length_le_natCard.trans (by simpa [Cell] using ha))
  have hl : (bitEncode (c.support.map coord)).length ≤
      (x.length * x.length + 1) * (2 * (3 * x.length + 1) + 1) := by
    refine (length_encode_list_le (3 * x.length + 1) _ ?_).trans (Nat.mul_le_mul_right _ hL)
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hp
    have h₁ := Nat.size_le.mpr ((z.1.isLt.trans_le hr).trans (Nat.lt_two_pow_self))
    have h₂ := Nat.size_le.mpr ((z.2.isLt.trans_le hcol).trans (Nat.lt_two_pow_self))
    change (delimit (bitEncode z.1.val) ++ bitEncode z.2.val).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have ht : (bitEncode (table i d)).length ≤
      x.length * (2 * (x.length * (2 * (x.length * x.length) + 1)) + 1) := by
    refine (length_encode_list_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by simpa [table] using hr))
    intro row hrow
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using hcol))
    intro n hn
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hn
    exact Nat.size_le.mpr (((hd _).trans ha).trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode (c.support.map coord)) ++ bitEncode (table i d)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]

private theorem sound {i : Inst} {C : Cert} (h : Accept i C) :
    WellFormed i ∧ CountryRoadFeasible i := by
  obtain ⟨⟨hr, hc, hw, hb⟩, hd, hl, hs⟩ := h
  obtain ⟨u, c, hcycle, he⟩ := loop_iff.mp hl
  rw [he] at hs
  exact ⟨⟨hr, hc, hw, hb, fun k hk => connected_of_rooted (hd k hk)⟩,
    u, c, hcycle, (rules_iff hcycle).mp hs⟩

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CountryRoadFeasible i) :
    ∃ C : Cert, (bitEncode C).length ≤ 20 * (x.length + 1) ^ 4 ∧ Accept i C := by
  obtain ⟨u, c, hc, hs⟩ := hf
  obtain ⟨d, hd, hr⟩ := depths hw
  exact ⟨(c.support.map coord, table i d), short hx hc d hd,
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩, hr, loop_iff.mpr ⟨u, c, hc, rfl⟩,
    (rules_iff hc).mpr hs⟩

end MetaMathlibExt.Complexity.NPComplete.CountryRoad

/-! ### Polynomial-time checks on decoded data -/

namespace Cslib.Complexity.PolynomialEncoding.DecodedReads

open MetaMathlibExt.Complexity.NPComplete.CountryRoad

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private theorem Reads.lift {f : A → B} (hf : Reads f) : Reads fun z : A × D => f z.1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ hx => h _ _ (decode_pair_fields hx).1⟩

private theorem Tests.comp {f : A → B} {P : B → Prop} (hp : Tests P) (hf : Reads f) :
    Tests fun a => P (f a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hp
  exact ⟨_, hr.comp hs, fun x a hx => k _ _ (h x a hx)⟩

private theorem Tests.imp {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using hp.neg.or hq

private theorem Reads.succ {f : A → ℕ} (hf : Reads f) : Reads fun a => f a + 1 := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨_, polyEncodeAdd hr (polyConst (bitEncode 1)), fun x a hx => ?_⟩
  rw [Option.some.inj (h x a hx)]
  exact bitDecode_bitEncode _

private theorem Reads.head {l : A → List B} (hl : Reads l) (d : B) :
    Reads fun a => (l a).headD d := by
  have he (t : List B) : t.headD d = t.getD 0 d := by cases t <;> rfl
  simp_rw [he]
  exact hl.get (.const 0) d

private theorem Reads.tail {l : A → List B} (hl : Reads l) : Reads fun a => (l a).tail := by
  obtain ⟨r, hr, h⟩ := hl
  refine ⟨_, hr.comp polyAfterFrame, fun x a hx => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (h x a hx)
  have he : afterFrame (r x) = (bs.tail.map delimit).flatten := by
    rw [blocks_decode_sound hb]
    cases bs <;> simp
  change (undelimitBlocks (afterFrame (r x))).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  apply List.mapM_eq_some_iff_forall₂.mpr
  dsimp only
  generalize l a = L at hm ⊢
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact .nil
  | cons _ ht => exact ht

private theorem mark_length {x : Bits} {l : List B} (h : bitDecode x = some l) :
    (marks [true] x).length = l.length := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, marks_frames, length_eq_of_mapM_eq_some bitDecode hm]
  generalize bs.length = n
  induction n <;> simp_all only [List.replicate_zero, List.flatten_nil, List.length_nil,
    List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons, Nat.add_comm]

private theorem Reads.len {l : A → List B} (hl : Reads l) : Reads fun a => (l a).length := by
  obtain ⟨r, hr, h⟩ := hl
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  refine ⟨_, (PolyCount.length (hr.comp hm)).binary, fun x a hx => ?_⟩
  simp only [Function.comp_apply, bitDecode_bitEncode, mark_length (h x a hx)]

-- A state consists of a unary countdown, the unchanged context and one bit per hit so far.
-- There is at most constant growth even on malformed states, as required by `iterate`.
private def countStep (t : Bits → Bool) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    let u := (firstFrame s).tail
    let x := firstFrame (afterFrame s)
    delimit u ++ (delimit x ++
      ((if t (delimit x ++ bitEncode u.length) then [true] else []) ++ afterFrame (afterFrame s)))

private theorem polyCountStep {t : Bits → Bool} (ht : IsPolyTime t) :
    IsPolyTime (countStep t) := by
  have hu := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hb := (polyPack hx (PolyCount.length hu).binary).comp ht
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hi (polyPack hu (polyPack hx
    (polyAppend (polyIte hb (polyConst [true]) (polyConst []))
      (polyAfterFrame.comp polyAfterFrame))))

private theorem count_run (t : Bits → Bool) (x : Bits) (P : ℕ → Prop)
    (ht : ∀ j : ℕ, t (delimit x ++ bitEncode j) = true ↔ P j) (u out : Bits) (m : ℕ)
    (hm : u.length ≤ m) :
    (afterFrame (afterFrame ((countStep t)^[m] (delimit u ++ (delimit x ++ out))))).length =
      tally u.length P + out.length := by
  induction u generalizing m out with
  | nil =>
    rw [Function.iterate_fixed (f := countStep t) (by simp [countStep])]
    simp [tally]
  | cons b u ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have step : countStep t (delimit (b :: u) ++ (delimit x ++ out)) =
          delimit u ++ (delimit x ++
            ((if t (delimit x ++ bitEncode u.length) then [true] else []) ++ out)) := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ite_false, List.tail_cons]
      rw [Function.iterate_succ_apply, step, ih _ m (by simpa using hm)]
      split
      · rename_i h
        simp [tally, List.range_succ, (ht _).mp h, Nat.add_assoc, Nat.add_comm]
      · rename_i h
        simp [tally, List.range_succ, mt (ht _).mpr h]

private theorem Reads.count {l : A → List B} {P : A → ℕ → Prop} (hl : Reads l)
    (hp : Tests fun z : A × ℕ => P z.1 z.2) : Reads fun a => tally (l a).length (P a) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨t, ht, k⟩ := hp
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have hs := polyPack (hr.comp hm) (polyPack hi (polyConst []))
  have hit := (polyCountStep ht).iterate 9 fun s => by
    have := length_frames s
    have := length_frames (afterFrame s)
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold countStep
    split
    · omega
    · dsimp only
      split <;> simp only [List.length_append, length_delimit, List.length_tail,
        List.length_nil, List.length_cons] <;> omega
  refine ⟨_, (PolyCount.length (((hs.comp hit).comp polyAfterFrame).comp polyAfterFrame)).binary,
    fun x a hx => ?_⟩
  have he (j : ℕ) : t (delimit x ++ bitEncode j) = true ↔ P a j :=
    k _ (a, j) (by simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
      hx, bitDecode_bitEncode, Option.map_some])
  simp only [Function.comp_apply, id_eq, bitDecode_bitEncode]
  rw [count_run t x (P a) he _ [] _ (by simp [length_bitEncode_bits, length_delimit]; omega),
    mark_length (h x a hx), List.length_nil, Nat.add_zero]

private theorem Tests.bounded {l : A → List B} {P : A → ℕ → Prop} (hl : Reads l)
    (hp : Tests fun z : A × ℕ => P z.1 z.2) : Tests fun a => ∀ j < (l a).length, P a j := by
  have he (n : ℕ) (Q : ℕ → Prop) : tally n Q = n ↔ ∀ j < n, Q j := by
    classical
    simpa only [List.length_range, List.mem_range, decide_eq_true_eq, tally] using
      (List.length_filter_eq_length_iff (l := List.range n) (p := fun j => decide (Q j)))
  simpa only [he] using Tests.eq (Reads.count (P := P) hl hp) hl.len

private theorem Reads.value {m : A → Matrix} {p : A → Pt} (hm : Reads m) (hp : Reads p) :
    Reads fun a => atPt (m a) (p a) :=
  (hm.get hp.fst []).get hp.snd 0

private theorem Tests.same {p q : A → Pt} (hp : Reads p) (hq : Reads q) :
    Tests fun a => p a = q a := by
  simp_rw [Prod.ext_iff]
  exact (Tests.eq hp.fst hq.fst).and (Tests.eq hp.snd hq.snd)

private theorem Tests.next {p q : A → Pt} (hp : Reads p) (hq : Reads q) :
    Tests fun a => Next (p a) (q a) :=
  ((Tests.or (Tests.eq hp.fst.succ hq.fst) (Tests.eq hq.fst.succ hp.fst)).and
    (Tests.eq hp.snd hq.snd)).or
    ((Tests.or (Tests.eq hp.snd.succ hq.snd) (Tests.eq hq.snd.succ hp.snd)).and
      (Tests.eq hp.fst hq.fst))

private theorem Tests.mem {l : A → List Pt} {p : A → Pt} (hl : Reads l) (hp : Reads p) :
    Tests fun a => p a ∈ l a := by
  simpa using Tests.any (P := fun a b => b = p a) hl (Tests.same Reads.input.snd hp.lift)

private theorem Tests.every {i : A → Inst} {P : A → Pt → Prop} (hi : Reads i)
    (hp : Tests fun z : A × Pt => P z.1 z.2) : Tests fun a => Every (i a) (P a) := by
  simp only [Every, Cell, Prod.forall, Fin.forall_iff, coord]
  apply Tests.bounded hi.fst
  apply Tests.bounded (hi.lift.fst.head [])
  exact hp.comp (Reads.input.fst.fst.pair (Reads.input.fst.snd.pair Reads.input.snd))

private theorem Tests.someCell {i : A → Inst} {P : A → Pt → Prop} (hi : Reads i)
    (hp : Tests fun z : A × Pt => P z.1 z.2) : Tests fun a => SomeCell (i a) (P a) := by
  simpa [Every, SomeCell] using (Tests.every (P := fun a p => ¬ P a p) hi hp.neg).neg

private theorem Tests.nodup {l : A → List Pt} (hl : Reads l) : Tests fun a => (l a).Nodup := by
  have he (L : List Pt) : L.Nodup ↔ ∀ j < L.length, ∀ k < L.length,
      L.getD j (0, 0) = L.getD k (0, 0) → j = k := by
    simp only [List.nodup_iff_injective_getElem, Function.Injective, Fin.forall_iff,
      Fin.mk.injEq]
    exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun k =>
      forall_congr' fun hk => by rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  simp_rw [he]
  apply Tests.bounded hl
  apply Tests.bounded hl.lift
  exact (Tests.same (hl.lift.lift.get Reads.input.fst.snd (0, 0))
    (hl.lift.lift.get Reads.input.snd (0, 0))).imp (Tests.eq Reads.input.fst.snd Reads.input.snd)

private theorem Tests.chain {l : A → List Pt} (hl : Reads l) :
    Tests fun a => (l a).IsChain Next := by
  have he (L : List Pt) : L.IsChain Next ↔ ∀ j < L.tail.length,
      Next (L.getD j (0, 0)) (L.getD (j + 1) (0, 0)) := by
    rw [List.isChain_iff_getElem, List.length_tail]
    simp only [Nat.lt_sub_iff_add_lt]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hj), List.getD_eq_getElem _ _ hj]
  simp_rw [he]
  apply Tests.bounded hl.tail
  exact Tests.next (hl.lift.get Reads.input.snd (0, 0))
    (hl.lift.get Reads.input.snd.succ (0, 0))

end Cslib.Complexity.PolynomialEncoding.DecodedReads

namespace MetaMathlibExt.Complexity.NPComplete.CountryRoad

/-! ### Composing the checks -/

section

variable {A : Type} [BitstringEncoding A] {i : A → Inst} {l : A → List Pt}

private theorem testShape (hi : Reads i) : Tests fun a => Shape (i a) := by
  have hc := (hi.fst.head []).len
  refine (Tests.lt (.const 0) hi.fst.len).and ((Tests.lt (.const 0) hc).and (Tests.and ?_ ?_))
  · apply Tests.all hi.fst
    exact Tests.eq Reads.input.snd.len hc.lift
  · apply Tests.all hi.fst
    apply Tests.all Reads.input.snd
    exact Tests.lt Reads.input.snd hi.snd.len.lift.lift

private theorem testRooted {d : A → Matrix} {k : A → ℕ} (hi : Reads i) (hd : Reads d)
    (hk : Reads k) : Tests fun a => Rooted (i a) (d a) (k a) := by
  unfold Rooted
  apply Tests.someCell hi
  refine (Tests.eq (hi.fst.lift.value Reads.input.snd) hk.lift).and ?_
  apply Tests.every hi.lift
  refine (Tests.eq (hi.fst.lift.lift.value Reads.input.snd) hk.lift.lift).imp
    ((Tests.same Reads.input.snd Reads.input.fst.snd).or ?_)
  apply Tests.someCell hi.lift.lift
  exact (Tests.eq (hi.fst.lift.lift.lift.value Reads.input.snd) hk.lift.lift.lift).and
    ((Tests.next Reads.input.fst.snd Reads.input.snd).and
      (Tests.lt (hd.lift.lift.lift.value Reads.input.snd)
        (hd.lift.lift.lift.value Reads.input.fst.snd)))

private theorem testLoop (hi : Reads i) (hl : Reads l) : Tests fun a => Loop (i a) (l a) := by
  refine Tests.and ?_ ((Tests.lt (.const 3) hl.len).and
    (Tests.and ?_ ((Tests.chain hl).and (Tests.nodup hl.tail))))
  · apply Tests.all hl
    exact (Tests.lt Reads.input.snd.fst hi.fst.len.lift).and
      (Tests.lt Reads.input.snd.snd (hi.fst.head []).len.lift)
  · unfold Closed
    apply Tests.bounded hl
    exact (Tests.eq Reads.input.snd.succ hl.len.lift).imp
      (Tests.same (hl.lift.get (.const 0) (0, 0)) (hl.lift.get Reads.input.snd (0, 0)))

private theorem testRules (hi : Reads i) (hl : Reads l) : Tests fun a => Rules (i a) (l a) := by
  unfold Rules
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_))
  · apply Tests.bounded hi.snd
    apply Tests.any hl.lift
    exact Tests.eq (hi.fst.lift.lift.value Reads.input.snd) Reads.input.fst.snd
  · apply Tests.bounded hi.snd
    simp only [← not_lt]
    apply Tests.neg
    apply Tests.lt (.const 1)
    apply Reads.count hl.tail.lift
    exact (Tests.eq (hi.fst.lift.lift.value (hl.lift.lift.get Reads.input.snd.succ (0, 0)))
      Reads.input.fst.snd).and (Tests.eq (hi.fst.lift.lift.value
        (hl.lift.lift.get Reads.input.snd (0, 0))) Reads.input.fst.snd).neg
  · apply Tests.bounded hi.snd
    have hq : Reads fun z : A × ℕ => clue (i z.1) z.2 := hi.snd.lift.get Reads.input.snd 0
    refine (Tests.eq hq (.const 0)).neg.imp (Tests.eq (Reads.succ ?_) hq)
    apply Reads.count hl.tail.lift
    exact Tests.eq (hi.fst.lift.lift.value (hl.lift.lift.get Reads.input.snd.succ (0, 0)))
      Reads.input.fst.snd
  · apply Tests.every hi
    apply Tests.every hi.lift
    exact (Tests.next Reads.input.fst.snd Reads.input.snd).imp
      ((Tests.eq (hi.fst.lift.lift.value Reads.input.fst.snd)
        (hi.fst.lift.lift.value Reads.input.snd)).neg.imp
          ((Tests.mem hl.lift.lift Reads.input.fst.snd).or
            (Tests.mem hl.lift.lift Reads.input.snd)))

end

private theorem testAccept : Tests fun a : Inst × Cert => Accept a.1 a.2 := by
  have hi := (Reads.input (A := Inst × Cert)).fst
  have hc := (Reads.input (A := Inst × Cert)).snd
  refine (testShape hi).and (Tests.and ?_ ((testLoop hi hc.fst).and (testRules hi hc.fst)))
  apply Tests.bounded hi.snd
  exact testRooted hi.lift hc.snd.lift Reads.input.snd

/-- **COUNTRY ROAD belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem countryRoad_mem_NP :
    countryRoadDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, htest⟩ := testAccept
  let verify := fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  have hv : IsPolyTime verify := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hl := polyDecodable_list polyDecodable_nat
    have hm := polyDecodable_list hl
    have hI : PolyDecodable Inst := polyDecodable_prod hm hl
    have hC : PolyDecodable Cert := polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) hm
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hC _ hw))
      ((polyPack hx hw).comp ht)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, verify]
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 4, verify, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [countryRoadDec, hx, verify]
  | some i =>
    have he {w : Bits} {C : Cert} (hw : bitDecode w = some C) :
        verify (x, w) = true ↔ Accept i C := by
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
      apply htest _ (i, C)
      rw [bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some, hx, hw, Option.map_some]
    simp only [countryRoadDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hlen, hC⟩ := complete hx hw hf
      exact ⟨bitEncode C, by simpa using hlen, (he (bitDecode_bitEncode C)).mpr hC⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some C => exact sound ((he hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.CountryRoad
