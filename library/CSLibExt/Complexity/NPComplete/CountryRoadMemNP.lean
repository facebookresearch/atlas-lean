/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CountryRoadDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# COUNTRY ROAD belongs to NP

The certificate lists the support of a closed walk, including the repeated endpoint,
and gives a depth for each cell. Within each region all cells except a single root must
have a neighbour of smaller depth in that region. The verifier counts entries and clue
cells at arrival positions, including the closing step. It checks that the walk visits
every region and covers every edge between distinct regions at one or both endpoints.
`Accept` states these tests on the decoded instance and certificate, `polyRaw_accept` shows
that they run in polynomial time, and `mem_NP_of_polyRaw` deduces membership in NP.
-/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

namespace MetaMathlibExt.Complexity.NPComplete.CountryRoad

private abbrev Inst := CountryRoadInstance
private abbrev Pt := ℕ × ℕ
private abbrev Matrix := List (List ℕ)
private abbrev Cert := List Pt × Matrix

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

private def tally (n : ℕ) (g : ℕ → Bool) : ℕ := ((List.range n).filter g).length

private def Closed (L : List Pt) : Prop := L.getD 0 (0, 0) = L.getD (L.length - 1) (0, 0)

private def Loop (i : Inst) (L : List Pt) : Prop :=
  (∀ p ∈ L, p.1 < rows i ∧ p.2 < cols i) ∧ 3 < L.length ∧ Closed L ∧
    L.IsChain Next ∧ L.tail.Nodup

private def Rules (i : Inst) (L : List Pt) : Prop :=
  (∀ k < regionCount i, ∃ p ∈ L, atPt i.1 p = k) ∧
  (∀ k < regionCount i, (tally L.tail.length fun j =>
    decide (atPt i.1 (L.getD (j + 1) (0, 0)) = k) &&
      !decide (atPt i.1 (L.getD j (0, 0)) = k)) ≤ 1) ∧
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
  rw [Closed, List.head_eq_getElem_zero, List.getLast_eq_getElem, List.getD_eq_getElem _ _ hp,
    List.getD_eq_getElem _ _ (by omega)]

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

private theorem tally_eq {α : Type} (l : List α) (f : α → Bool) (g : ℕ → Bool)
    (h : ∀ j (hj : j < l.length), g j = f l[j]) : tally l.length g = (l.filter f).length := by
  have hm : (List.range l.length).map g = l.map f :=
    List.ext_getElem (by simp) fun j _ hj => by simp [h j (by simpa using hj)]
  simpa only [tally, List.filter_map, List.length_map, Function.id_comp] using
    congrArg (fun b : List Bool => (b.filter id).length) hm

private theorem rules_iff {i : Inst} {u : Cell i} {c : (Grid i).Walk u u} (hc : c.IsCycle) :
    Rules i (c.support.map coord) ↔ Solves i c := by
  have hent (k : ℕ) : (tally (c.support.map coord).tail.length fun j =>
      decide (atPt i.1 ((c.support.map coord).getD (j + 1) (0, 0)) = k) &&
        !decide (atPt i.1 ((c.support.map coord).getD j (0, 0)) = k)) =
      (c.darts.filter fun d => region i d.snd = k ∧ region i d.fst ≠ k).length := by
    rw [show (c.support.map coord).tail.length = c.darts.length by simp]
    apply tally_eq
    intro j hj
    have hj' : j + 1 < c.support.length := by simpa using hj
    have hf : c.support[j] = c.darts[j].fst := by simp
    have hs : c.support[j + 1] = c.darts[j].snd := by simp
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _
      (by simpa using Nat.lt_of_succ_lt hj'), List.getElem_map, List.getElem_map, hf, hs,
      Bool.decide_and, decide_not]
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
      rfl
    · rw [← List.toFinset_card_of_nodup (hc.support_nodup.filter f), List.toFinset_filter]
      congr 1
      ext x
      have hm : x ∈ c.support ↔ x ∈ c.support.tail := by
        rw [← c.cons_tail_support, List.tail_cons, List.mem_cons]
        exact or_iff_right_of_imp (fun h => h.symm ▸ c.end_mem_tail_support hc.not_nil)
      simp [f, hm, and_comm]
  simp only [Rules, Solves, hent, hnum, Every, next_iff, List.mem_map_of_injective coord_inj]
  simp only [List.mem_map, exists_exists_and_eq_and, atPt, coord, region]

/-! ### Soundness and completeness -/

private theorem sound {i : Inst} {C : Cert} (h : Accept i C) :
    WellFormed i ∧ CountryRoadFeasible i := by
  obtain ⟨⟨hr, hc, hw, hb⟩, hd, hl, hs⟩ := h
  obtain ⟨u, c, hcycle, he⟩ := loop_iff.mp hl
  rw [he] at hs
  exact ⟨⟨hr, hc, hw, hb, fun k hk => connected_of_rooted (hd k hk)⟩,
    u, c, hcycle, (rules_iff hcycle).mp hs⟩

-- For a well-formed feasible instance of encoded length `n`, the certificate built here, a cycle
-- that solves the puzzle and a table of depths, has encoded length at most `16 * (n + 1) ^ 2`.
private theorem complete {i : Inst} (hw : WellFormed i) (hf : CountryRoadFeasible i) :
    ∃ C : Cert, Accept i C ∧ (bitEncode C).length ≤ 16 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨u, c, hc, hs⟩ := hf
  obtain ⟨d, hd, hr⟩ := depths hw
  refine ⟨(c.support.map coord, table i d), ⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩, hr,
    loop_iff.mpr ⟨u, c, hc, rfl⟩, (rules_iff hc).mpr hs⟩, ?_⟩
  generalize hn : (bitEncode i).length = n
  -- The rows have equal length, and every cell takes at least one bit.
  have area : rows i * cols i ≤ n := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode i.1)
    rw [List.map_congr_left hw.2.2.1, List.map_const', List.sum_replicate, smul_eq_mul] at h
    rw [length_bitEncode_prod] at hn
    exact h.trans (by omega)
  have hrow : rows i ≤ n := (Nat.le_mul_of_pos_right _ hw.2.1).trans area
  have hcol : cols i ≤ n := (Nat.le_mul_of_pos_left _ hw.1).trans area
  have hL : (bitEncode (c.support.map coord)).length ≤ (n + 1) * (2 * (3 * n + 1) + 1) := by
    refine (length_bitEncode_list_le fun p hp => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hp
      have := size_le_self z.1.val
      have := size_le_self z.2.val
      simp only [coord, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map, c.length_support]
      exact Nat.succ_le_succ (hc.length_le_natCard.trans (by simpa [Cell] using area))
  have hD : (bitEncode (table i d)).length ≤ rows i * (2 * (cols i * (2 * n + 1)) + 1) := by
    refine (length_bitEncode_list_le (m := cols i * (2 * n + 1)) fun row h => ?_).trans
      (by simp [table])
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp h
    refine (length_bitEncode_list_le (m := n) fun k h => ?_).trans (by simp)
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp h
    exact BinaryNatEncoding.length_bitEncode _ ▸ (size_le_self _).trans ((hd _).trans area)
  rw [length_bitEncode_prod]
  nlinarith [Nat.mul_le_mul_right (2 * n + 1) area]

/-! ### Membership in NP -/

open Classical in
private theorem polyRaw_accept : PolyRaw fun z : Inst × Cert => decide (Accept z.1 z.2) := by
  have every {i : Inst} {P : Pt → Prop} : Every i P ↔
      ∀ r ∈ List.range (rows i), ∀ c ∈ List.range (cols i), P (r, c) := by
    simp [Every, Fin.forall_iff, coord]
  have someCell {i : Inst} {P : Pt → Prop} : SomeCell i P ↔
      ∃ r ∈ List.range (rows i), ∃ c ∈ List.range (cols i), P (r, c) := by
    simp [SomeCell, Fin.exists_iff, coord]
  have below {n : ℕ} {P : ℕ → Prop} : (∀ k < n, P k) ↔ ∀ k ∈ List.range n, P k := by simp
  have imp {p q : Prop} [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by by_cases p <;> simp [*]
  have chain {L : List Pt} : L.IsChain Next ↔ ∀ j ∈ List.range (L.drop 1).length,
      Next (L.getD j (0, 0)) (L.getD (j + 1) (0, 0)) := by
    simp only [List.isChain_iff_getElem, List.mem_range, List.length_drop, Nat.lt_sub_iff_add_lt]
    exact forall₂_congr fun j hj => by
      rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hj), List.getD_eq_getElem _ _ hj]
  simp only [Accept, Shape, Rooted, Loop, Closed, Rules, tally, every, someCell, below, chain,
    Next, atPt, clue, ← List.drop_one, ← List.dedup_eq_self, ← not_lt]
  simp only [List.decide_forall_mem, List.decide_exists_mem, imp, Bool.decide_and, Bool.decide_or]
  fun_prop

/-- **COUNTRY ROAD belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem countryRoad_mem_NP :
    countryRoadDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CountryRoadFeasible i)
    (polyCanonical_prod (polyCanonical_list hc) hc) (polyDecodable_prod (polyDecodable_list hd) hd)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) (polyCanonical_list hc))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) (polyDecodable_list hd))
    (fun x => ?_) polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h))
    (.C 16 * (.X + 1) ^ 2) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := CountryRoadInstance) x <;> simp [countryRoadDec, hx]
  · simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.CountryRoad
