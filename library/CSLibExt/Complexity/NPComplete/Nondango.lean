/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NondangoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NONDANGO is NP-complete

A row of tiles tests a monotone clause. A column transmits a truth value from top to bottom,
allowing it to change from false to true, but not back. Positive rows precede negative ones,
so no column can witness opposite literals. Two diagonal triples cross the signals inside
each tile. A forced black circle in each triple prevents its other two circles from both
being black.

Source: S. Ruangwises, *Nondango is NP-complete*, arXiv:2310.11447 (2023), Theorem 1
(not read; unverified), https://arxiv.org/abs/2310.11447. The reduction below is derived here.

## Membership in NP

A certificate gives each cell its distance within its region to the selected circle. The verifier
only needs to check that each region has one zero, that zeros mark circles, and that every
nonzero label has a smaller neighbor in the region. It also checks the four kinds of triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nondango

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Region (i : NondangoInstance) (k : ℕ) := {p : Cell i | (entry i p).1 = k}

private abbrev graph (i : NondangoInstance) (k : ℕ) :=
  (grid (rows i) (cols i)).induce {p | (entry i p).1 = k}

private def Descent (i : NondangoInstance) (d : Cell i → ℕ) : Prop :=
  ∀ p, d p = 0 ∨ ∃ q, (entry i q).1 = (entry i p).1 ∧ (grid (rows i) (cols i)).Adj p q ∧
    d q < d p

variable {i : NondangoInstance}

private theorem connected {d : Cell i → ℕ} (hd : Descent i d) {k : ℕ}
    (hk : {p | d p = 0 ∧ (entry i p).1 = k}.ncard = 1) : (graph i k).Connected := by
  rw [Set.ncard_eq_one] at hk
  obtain ⟨p, hp⟩ := hk
  obtain ⟨⟨_, hpk⟩, hu⟩ := Set.eq_singleton_iff_unique_mem.mp hp
  let s : Region i k := ⟨p, hpk⟩
  have reach (v : Region i k) : (graph i k).Reachable v s := by
    induction hn : d v.val using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      rcases hd v.val with hv | ⟨q, hq, ha, hlt⟩
      · rw [show v = s from Subtype.ext (hu _ ⟨hv, v.property⟩)]
      · let w : Region i k := ⟨q, hq.trans v.property⟩
        have hw : (graph i k).Adj v w := ha
        exact hw.reachable.trans (ih _ (hlt.trans_eq hn) w rfl)
  have : Nonempty (Region i k) := ⟨s⟩
  exact SimpleGraph.Connected.mk fun v w => (reach v).trans (reach w).symm

private theorem distances (hw : WellFormed i) {B : Set (Cell i)} (hs : Solves i B) :
    ∃ d : Cell i → ℕ, Descent i d ∧ {p | d p = 0} = B ∧
      ∀ p, d p < rows i * cols i := by
  classical
  have valid (k : ℕ) (v : Region i k) : k < i.1 := by
    rw [← show (entry i v.val).1 = k from v.property]
    have hr : i.2.getD v.val.1 [] ∈ i.2 := by
      rw [List.getD_eq_getElem _ _ v.val.1.isLt]
      exact List.getElem_mem _
    apply hw.2.2.2.1 _ hr
    unfold entry
    rw [List.getD_eq_getElem _ _ (show v.val.2.val < (i.2.getD v.val.1 []).length by
      rw [hw.2.2.1 _ hr]; exact v.val.2.isLt)]
    exact List.getElem_mem _
  have roots (k : ℕ) (v : Region i k) : ∃ s : Region i k,
      s.val ∈ B ∧ ∀ w : Region i k, w.val ∈ B → w = s := by
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (hs.2.1 k (valid k v))
    obtain ⟨⟨hb, hk'⟩, hu⟩ := Set.eq_singleton_iff_unique_mem.mp hp
    exact ⟨⟨p, hk'⟩, hb, fun w h => Subtype.ext (hu _ ⟨h, w.property⟩)⟩
  let root := fun k v => (roots k v).choose
  let D := fun k (v : Region i k) => (graph i k).dist (root k v) v
  let d := fun p : Cell i => D (entry i p).1 ⟨p, rfl⟩
  have dist (k : ℕ) (v w : Region i k) : d w.val = (graph i k).dist (root k v) w := by
    have he : root k w = root k v := (roots k v).choose_spec.2 _ (roots k w).choose_spec.1
    rw [← he]
    rcases w with ⟨p, (e : (entry i p).1 = k)⟩
    subst k
    rfl
  have link (k : ℕ) (v : Region i k) : (graph i k).Connected := hw.2.2.2.2 k (valid k v)
  have step (k : ℕ) (v : Region i k) (h : v ≠ root k v) :
      ∃ w : Region i k, (graph i k).Adj v w ∧ d w.val < d v.val := by
    obtain ⟨w, ha, he⟩ := SimpleGraph.exists_parent (link k v) h
    exact ⟨w, ha, by rw [dist k v w, dist k v v, ← he]; exact Nat.lt_succ_self _⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · intro p
    let v : Region i (entry i p).1 := ⟨p, rfl⟩
    by_cases h : v = root _ v
    · left
      exact (dist _ v v).trans (by rw [← h, SimpleGraph.dist_self])
    obtain ⟨w, ha, hlt⟩ := step _ v h
    exact Or.inr ⟨w.val, w.property, ha, hlt⟩
  · ext p
    let v : Region i (entry i p).1 := ⟨p, rfl⟩
    change d v.val = 0 ↔ v.val ∈ B
    constructor
    · intro hz
      by_cases h : v = root _ v
      · exact h.symm ▸ (roots _ v).choose_spec.1
      obtain ⟨w, _, hlt⟩ := step _ v h
      exact absurd (hlt.trans_eq hz) (Nat.not_lt_zero _)
    · intro hb
      have he : v = root _ v := (roots _ v).choose_spec.2 v hb
      rw [dist _ v v, ← he, SimpleGraph.dist_self]
  · intro p
    let v : Region i (entry i p).1 := ⟨p, rfl⟩
    obtain ⟨w, hw', he⟩ := (link _ v |>.preconnected (root _ v) v).exists_path_of_dist
    have hc : Fintype.card (Region i (entry i p).1) ≤ Fintype.card (Cell i) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change d v.val < _
    rw [dist _ v v, ← he]
    exact hw'.length_lt.trans_le (hc.trans (by simp [Cell]))

private abbrev Pos := ℕ × ℕ
private abbrev Table := List (List ℕ)

private def points (i : NondangoInstance) : List Pos :=
  (List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun c => (r, c)

private def coord (p : Cell i) : Pos := (p.1, p.2)

private def value (i : NondangoInstance) (p : Pos) := (i.2.getD p.1 []).getD p.2 (0, false)
private def label (t : Table) (p : Pos) := (t.getD p.1 []).getD p.2 0

private def adjacent (p q : Pos) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

private def line (p q s : Pos) : Prop :=
  (p.1 = q.1 ∧ q.1 = s.1 ∧ p.2 + 1 = q.2 ∧ q.2 + 1 = s.2) ∨
  (p.2 = q.2 ∧ q.2 = s.2 ∧ p.1 + 1 = q.1 ∧ q.1 + 1 = s.1) ∨
  (p.1 + 1 = q.1 ∧ q.1 + 1 = s.1 ∧ p.2 + 1 = q.2 ∧ q.2 + 1 = s.2) ∨
  (p.1 + 1 = q.1 ∧ q.1 + 1 = s.1 ∧ q.2 + 1 = p.2 ∧ s.2 + 1 = q.2)

private def check (i : NondangoInstance) (t : Table) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ (∀ r ∈ i.2, r.length = cols i) ∧
  (∀ r ∈ i.2, ∀ e ∈ r, e.1 < i.1) ∧ ¬ i.2.flatten.length < i.1 ∧
  (∀ p ∈ points i, label t p = 0 ∨ ∃ q ∈ points i, (value i q).1 = (value i p).1 ∧
    adjacent p q ∧ label t q < label t p) ∧
  (∀ p ∈ points i, label t p = 0 → (value i p).2 = true) ∧
  (∀ k ∈ List.range i.2.flatten.length, k < i.1 →
    ∃ p ∈ points i, (label t p = 0 ∧ (value i p).1 = k) ∧
      ∀ q ∈ points i, (label t q = 0 ∧ (value i q).1 = k) → q.1 = p.1 ∧ q.2 = p.2) ∧
  ∀ p ∈ points i, ∀ q ∈ points i, ∀ s ∈ points i, line p q s → (value i p).2 = true →
    (value i q).2 = true → (value i s).2 = true →
    ¬ ((label t p = 0 ∧ label t q = 0 ∧ label t s = 0) ∨
       (¬ label t p = 0) ∧ (¬ label t q = 0) ∧ ¬ label t s = 0)

private theorem check_iff (t : Table) : check i t ↔
    WellFormed i ∧ Descent i (fun p => label t (coord p)) ∧
      Solves i {p | label t (coord p) = 0} := by
  have mem (p : Pos) : p ∈ points i ↔ ∃ x : Cell i, p = coord x := by
    simp [points, coord, Prod.exists, Fin.exists_iff, Prod.ext_iff]
  have allP (P : Pos → Prop) : (∀ p ∈ points i, P p) ↔ ∀ x : Cell i, P (coord x) := by
    exact ⟨fun h x => h _ ((mem _).mpr ⟨x, rfl⟩), fun h p hp => by
      obtain ⟨x, rfl⟩ := (mem p).mp hp; exact h x⟩
  have exP (P : Pos → Prop) : (∃ p ∈ points i, P p) ↔ ∃ x : Cell i, P (coord x) := by
    simp only [mem]; simp
  have eq (x y : Cell i) : ((coord x).1 = (coord y).1 ∧ (coord x).2 = (coord y).2) ↔ x = y :=
    by simp [coord, Prod.ext_iff, Fin.ext_iff]
  have adj (x y : Cell i) : adjacent (coord x) (coord y) ↔ (grid (rows i) (cols i)).Adj x y := by
    simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff,
      adjacent, coord]
  have tri (x y z : Cell i) : line (coord x) (coord y) (coord z) ↔ Consecutive x y z := by
    simp only [line, coord, Consecutive, Fin.ext_iff]
  have en (x : Cell i) : value i (coord x) = entry i x := rfl
  let d := fun x : Cell i => label t (coord x)
  let B := {x : Cell i | d x = 0}
  have one (k : ℕ) : {p ∈ B | (entry i p).1 = k}.ncard = 1 ↔
      ∃ p, (d p = 0 ∧ (entry i p).1 = k) ∧
        ∀ q, (d q = 0 ∧ (entry i q).1 = k) → q = p := by
    simp only [Set.ncard_eq_one, Set.eq_singleton_iff_unique_mem, Set.mem_ofPred_eq, B]
  simp only [check, allP, exP, eq, adj, en, tri, List.mem_range, not_lt]
  constructor
  · rintro ⟨hr, hc, hshape, he, hle, hd, hz, hu, hl⟩
    have hcount := fun k (hk : k < i.1) => (one k).mpr (hu k (hk.trans_le hle) hk)
    exact ⟨⟨hr, hc, hshape, he, fun k hk => connected (d := d) hd (hcount k hk)⟩,
      hd, hz, hcount, hl⟩
  · rintro ⟨⟨hr, hc, hshape, he, _⟩, hd, hz, hu, hl⟩
    refine ⟨hr, hc, hshape, he, ?_, hd, hz, fun k _ hk => (one k).mp (hu k hk), hl⟩
    have image (k : Fin i.1) : ∃ p : Cell i, (entry i p).1 = k := by
      obtain ⟨p, ⟨_, hp⟩, _⟩ := (one k).mp (hu k k.isLt)
      exact ⟨p, hp⟩
    choose f hf using image
    have hi : Function.Injective f := fun a b h => Fin.ext
      ((hf a).symm.trans ((congrArg (fun x => (entry i x).1) h).trans (hf b)))
    have e : i.2.map List.length = i.2.map (fun _ => cols i) := List.map_congr_left hshape
    rw [List.length_flatten, e, List.map_const', List.sum_replicate_nat]
    simpa [Cell, rows] using Fintype.card_le_of_injective f hi

/-! ### Polynomial time for the bounded checks -/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem readFst {v : A → B × C} (h : PolyRaw v) : PolyRaw (fun a => (v a).1) :=
  h.comp PolyRaw.fst

private theorem readSnd {v : A → B × C} (h : PolyRaw v) : PolyRaw (fun a => (v a).2) :=
  h.comp PolyRaw.snd

private theorem readGet {l : A → List B} {j : A → ℕ} {d : B} (h : PolyRaw l) (k : PolyRaw j) :
    PolyRaw (fun a => (l a).getD (j a) d) := by
  have hd : PolyRaw (fun xs : List B => xs.headD d) := by
    refine ⟨_, polyIte polyIsEmpty (polyConst (bitEncode d)) polyFirstFrame, ?_⟩
    rintro (_ | ⟨b, bs⟩)
    · rfl
    · have hne : (delimit (bitEncode b) ++ bitEncode bs).isEmpty = false := by
        cases h : bitEncode b <;> rfl
      simp only [PolyRaw.encode_cons, hne, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit,
        List.headD_cons]
  refine (((h.pair k).comp PolyRaw.dropTakeOne).comp hd).congr fun a => ?_
  simp [List.getD_eq_getElem?_getD, List.head?_take, List.head?_drop]

private theorem readLength {l : A → List B} (h : PolyRaw l) :
    PolyRaw (fun a => (l a).length) := h.comp PolyRaw.length

private theorem readRange {l : A → List B} (h : PolyRaw l) :
    PolyRaw (fun a => List.range (l a).length) := h.comp PolyRaw.rangeLength

private theorem readFlatten {l : A → List (List B)} (h : PolyRaw l) :
    PolyRaw (fun a => (l a).flatten) := h.comp PolyRaw.flatten

private theorem readSucc {f : A → ℕ} (h : PolyRaw f) : PolyRaw (fun a => f a + 1) :=
  h.comp PolyRaw.succ

private theorem readPoints {f : A → NondangoInstance} (h : PolyRaw f) :
    PolyRaw (fun a => points (f a)) := by
  unfold points rows cols
  simp only [List.headD_eq_getD]
  apply PolyRaw.listFlatMap (readRange (readSnd h))
  apply PolyRaw.listMap (readRange (readGet (readSnd (PolyRaw.fst.comp h)) (PolyRaw.const 0)))
  exact PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

open Classical in
private def Tests (p : A → Prop) := PolyRaw (fun a => decide (p a))

variable {p q : A → Prop} {f g : A → ℕ}

private theorem Tests.and (hp : Tests p) (hq : Tests q) : Tests (fun a => p a ∧ q a) :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.or (hp : Tests p) (hq : Tests q) : Tests (fun a => p a ∨ q a) :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.not (hp : Tests p) : Tests (fun a => ¬p a) :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.imp (hp : Tests p) (hq : Tests q) : Tests (fun a => p a → q a) := by
  simpa only [imp_iff_not_or] using hp.not.or hq

private theorem Tests.eq (hf : PolyRaw f) (hg : PolyRaw g) : Tests (fun a => f a = g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.lt (hf : PolyRaw f) (hg : PolyRaw g) : Tests (fun a => f a < g a) :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.flag {b : A → Bool} (h : PolyRaw b) : Tests (fun a => b a = true) :=
  h.congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.ex {l : A → List B} {r : A → B → Prop} (h : PolyRaw l)
    (k : Tests (fun z : A × B => r z.1 z.2)) : Tests (fun a => ∃ b ∈ l a, r a b) := by
  classical
  have step : PolyRaw (fun z : A × B => if decide (r z.1 z.2) then [true] else []) :=
    PolyRaw.ite k (PolyRaw.const _) (PolyRaw.const _)
  have m := PolyRaw.listFlatMap (f := fun a b => if decide (r a b) then [true] else []) h step
  unfold Tests
  refine PolyRaw.congr (Tests.lt (PolyRaw.const 0) (readLength m)) fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_pos_iff_exists_mem, List.mem_flatMap]
  constructor
  · rintro ⟨_, b, hb, he⟩
    split at he
    · exact ⟨b, hb, by assumption⟩
    · contradiction
  · rintro ⟨b, hb, h'⟩
    exact ⟨true, b, hb, by simp [h']⟩

private theorem Tests.all {l : A → List B} {r : A → B → Prop} (h : PolyRaw l)
    (k : Tests (fun z : A × B => r z.1 z.2)) : Tests (fun a => ∀ b ∈ l a, r a b) := by
  simpa only [not_exists, not_and, not_not] using (Tests.ex (r := fun a b => ¬r a b) h k.not).not

end

set_option maxHeartbeats 1600000 in
-- The three nested cell quantifiers expand into a large composition of raw maps.
private theorem testCheck : Tests (fun z : NondangoInstance × Table => check z.1 z.2) := by
  simp only [check, line, adjacent, label, value, rows, cols, List.headD_eq_getD]
  with_reducible repeat' first
    | apply Tests.and | apply Tests.or | apply Tests.not | apply Tests.all | apply Tests.ex
    | apply Tests.imp | apply Tests.lt | apply Tests.eq | apply Tests.flag
    | exact PolyRaw.id | apply PolyRaw.const | apply readPoints | apply readGet
    | apply readFst | apply readSnd | apply readLength | apply readRange | apply readFlatten
    | apply readSucc

private noncomputable def verify (z : List Bool × List Bool) : Bool := by
  classical
  exact (bitDecode (α := NondangoInstance × Table) (delimit z.1 ++ z.2)).elim false
    (fun a => decide (check a.1 a.2))

private theorem polyVerify : IsPolyTime verify := by
  have hc : PolyCanonical (NondangoInstance × Table) := polyCanonical_prod
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable (NondangoInstance × Table) := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
    (PolyRaw.decodeElim hc hd testCheck false)) ?_
  rintro ⟨x, w⟩
  simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X
  n * (Polynomial.C 2 * (n * (Polynomial.C 2 * n + 1)) + 1)

private theorem certificate {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    {B : Set (Cell i)} (hs : Solves i B) :
    ∃ t : Table, (bitEncode t).length ≤ bound.eval x.length ∧ check i t := by
  obtain ⟨d, hd, hB, hlt⟩ := distances hw hs
  let t := List.ofFn fun r : Fin (rows i) => List.ofFn fun c : Fin (cols i) => d (r, c)
  have ha : rows i * cols i ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (decode_pair_fields hx).2
    have e : i.2.map List.length = i.2.map (fun _ => cols i) := List.map_congr_left hw.2.2.1
    rw [e, List.map_const', List.sum_replicate_nat] at h
    exact h.trans (by have := length_frames x; omega)
  refine ⟨t, ?_, (check_iff t).mpr ?_⟩
  · have hr : rows i ≤ x.length := decoded_snd_list_length_le hx
    have hc : cols i ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1).trans ha
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X]
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le (x.length * (2 * x.length + 1))
      t ?_).trans (Nat.mul_le_mul_right _ (by simpa [t] using hr))
    intro row hrow
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    apply bounded_nat_list_encode_length_le _ _ (by simpa using hc)
    intro a h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    exact (hlt _).trans_le ha
  · have e : (fun p : Cell i => label t (coord p)) = d := by
      funext p
      simp [label, coord, t, List.getD_eq_getElem?_getD]
    rw [e, show {p : Cell i | label t (coord p) = 0} = B from by
      change {p | (fun q : Cell i => label t (coord q)) p = 0} = B; rw [e, hB]]
    exact ⟨hw, hd, hs⟩

private theorem nondango_mem_NP : nondangoDec ∈ NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  have ev (w : List Bool) : verify (x, w) = true ↔
      ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ check i t := by
    unfold verify
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    cases hx : bitDecode (α := NondangoInstance) x <;> cases hw : bitDecode (α := Table) w <;>
      simp [hx, hw]
  cases hx : bitDecode (α := NondangoInstance) x with
  | none => simp [nondangoDec, hx, ev]
  | some i =>
    simp only [nondangoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, B, hs⟩
      obtain ⟨t, ht, h⟩ := certificate hx hw hs
      exact ⟨bitEncode t, ht, (ev _).mpr ⟨i, t, hx, bitDecode_bitEncode _, h⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨j, t, hj, _, hc⟩ := (ev w).mp h
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      obtain ⟨hw, _, hs⟩ := (check_iff t).mp hc
      exact ⟨hw, _, hs⟩

/-! ## Hardness: the crossing tile

The four wire rooms have a circle at either end. The west room can also select a gate on
its north or south side, according to the literal. Omitting the outer circles at the left
and right edges forces each horizontal wire to use a gate. Each tile has its own ten
regions, including the six singleton pins. No region crosses a tile boundary.
-/

private abbrev Gate := ℕ → ℕ → Bool → Prop
private abbrev Ink := ℕ → ℕ → Pos → Prop

private def Inside (p : Pos) : Prop := p.1 < 12 ∧ p.2 < 12

private instance instDecInside (p : Pos) : Decidable (Inside p) := by unfold Inside; infer_instance

-- Rooms 0, 1, 2 and 3 carry the west, east, north and south wires. The six other rooms
-- each consist of one pin. Coordinates throughout are (row, column).
private def room (p : Pos) : ℕ :=
  if p = (4, 4) then 4 else if p = (4, 7) then 5 else
  if p = (1, 4) then 6 else if p = (11, 4) then 7 else
  if p = (5, 0) then 8 else if p = (0, 5) then 9 else
  if p.2 < 5 ∨ p = (6, 5) then 0 else if 6 < p.2 ∨ p = (5, 6) then 1 else
  if p.1 < 6 then 2 else 3

private def home (k : ℕ) : Pos :=
  if k = 0 then (2, 2) else if k = 1 then (2, 9) else
  if k = 2 then (2, 5) else if k = 3 then (9, 5) else
  if k = 4 then (4, 4) else if k = 5 then (4, 7) else
  if k = 6 then (1, 4) else if k = 7 then (11, 4) else
  if k = 8 then (5, 0) else (0, 5)

private def toward (u v : ℕ) := if u < v then u + 1 else u - 1

private def parentSite (p : Pos) : Pos :=
  let z := home (room p)
  if (room p < 2 ∧ p.2 ≠ z.2) ∨ p.1 = z.1 then (p.1, toward p.2 z.2)
  else (toward p.1 z.1, p.2)

private def depth (p : Pos) :=
  let z := home (room p)
  (p.1 - z.1 + (z.1 - p.1)) + (p.2 - z.2 + (z.2 - p.2))

private instance instDecAdjacent (p q : Pos) : Decidable (adjacent p q) := by
  unfold adjacent
  infer_instance

private theorem home_spec (k : ℕ) (hk : k < 10) : Inside (home k) ∧ room (home k) = k := by
  have h : ∀ t : Fin 10, Inside (home t) ∧ room (home t) = t := by decide +kernel
  exact h ⟨k, hk⟩

set_option maxHeartbeats 3200000 in
-- This finite check certifies a decreasing step in each of the 144 local positions.
private theorem site_spec (p : Pos) (hp : Inside p) :
    room p < 10 ∧ (4 ≤ room p → p = home (room p)) ∧
    (p = home (room p) ∨ (Inside (parentSite p) ∧ room (parentSite p) = room p ∧
      adjacent p (parentSite p) ∧ depth (parentSite p) < depth p)) := by
  have h : ∀ a b : Fin 12, let t : Pos := (a, b)
                           room t < 10 ∧ (4 ≤ room t → t = home (room t)) ∧
                           (t = home (room t) ∨ (Inside (parentSite t) ∧
                             room (parentSite t) = room t ∧ adjacent t (parentSite t) ∧
                             depth (parentSite t) < depth t)) := by decide +kernel
  exact h ⟨_, hp.1⟩ ⟨_, hp.2⟩

private def Mark (w : ℕ) (g : Gate) (r c : ℕ) (p : Pos) : Prop :=
  4 ≤ room p ∨ (p = (5, 1) ∧ 0 < c) ∨ p = (6, 5) ∨
    (p = (1, 3) ∧ g r c true) ∨ (p = (11, 3) ∧ g r c false) ∨
    (p = (5, 11) ∧ c + 1 < w) ∨ p = (5, 6) ∨
    p = (1, 5) ∨ p = (5, 5) ∨ p = (11, 5) ∨ p = (6, 6)

private def number (w r c k : ℕ) := (r * w + c) * 10 + k

open Classical in
private noncomputable def square (w : ℕ) (g : Gate) (y x : ℕ) : ℕ × Bool :=
  let p := (y % 12, x % 12)
  (number w (y / 12) (x / 12) (room p), decide (Mark w g (y / 12) (x / 12) p))

private noncomputable def board (h w : ℕ) (g : Gate) : NondangoInstance :=
  (h * w * 10, (List.range (h * 12)).map fun y => (List.range (w * 12)).map (square w g y))

variable {h w : ℕ} {g : Gate}

private theorem num_lt {r c k : ℕ} (hr : r < h) (hc : c < w) (hk : k < 10) :
    number w r c k < h * w * 10 := by
  have := Nat.mul_le_mul_right w hr
  rw [Nat.succ_mul] at this
  unfold number
  omega

private theorem num_inj {r c k u v j : ℕ} (hc : c < w) (hv : v < w) (hk : k < 10)
    (hj : j < 10) (e : number w r c k = number w u v j) : r = u ∧ c = v ∧ k = j := by
  unfold number at e
  have f : r * w + c = u * w + v := by omega
  have a : r = u := by
    rcases lt_trichotomy r u with h' | h' | h'
    · have := Nat.mul_le_mul_right w h'; rw [Nat.succ_mul] at this; omega
    · exact h'
    · have := Nat.mul_le_mul_right w h'; rw [Nat.succ_mul] at this; omega
  subst u
  omega

private theorem split_num (hw : 0 < w) {n : ℕ} (hn : n < h * w * 10) :
    ∃ r < h, ∃ c < w, ∃ k < 10, n = number w r c k := by
  refine ⟨n / 10 / w, (Nat.div_lt_iff_lt_mul hw).mpr (by omega), n / 10 % w,
    Nat.mod_lt _ hw, n % 10, by omega, ?_⟩
  unfold number
  rw [Nat.mul_comm (n / 10 / w), Nat.div_add_mod]
  omega

private theorem height : rows (board h w g) = h * 12 := by simp [rows, board]

private theorem width (hh : 0 < h) : cols (board h w g) = w * 12 := by
  unfold cols
  rw [List.headD_eq_getD, List.getD_eq_getElem _ _ (show 0 < (board h w g).2.length by
    change 0 < rows _; rw [height]; omega)]
  simp [board]

private structure Address (h w : ℕ) where
  r : ℕ
  c : ℕ
  p : Pos
  hr : r < h
  hc : c < w
  hp : Inside p

private def loc (g : Gate) (a : Address h w) : Cell (board h w g) :=
  (⟨a.r * 12 + a.p.1, by rw [height]; have := a.hr; have := a.hp.1; omega⟩,
   ⟨a.c * 12 + a.p.2, by rw [width (Nat.zero_le a.r |>.trans_lt a.hr)]
                         have := a.hc; have := a.hp.2; omega⟩)

private def addr (u : Cell (board h w g)) : Address h w where
  r := u.1.val / 12
  c := u.2.val / 12
  p := (u.1.val % 12, u.2.val % 12)
  hr := by have := u.1.isLt.trans_eq height; omega
  hc := by
    have y := u.1.isLt.trans_eq height
    have x := u.2.isLt.trans_eq (width (by omega))
    omega
  hp := by unfold Inside; dsimp; omega

private theorem loc_addr (u : Cell (board h w g)) : loc g (addr u) = u := by
  simp only [loc, addr, Prod.ext_iff, Fin.ext_iff]
  omega

private theorem addr_loc (a : Address h w) : addr (loc g a) = a := by
  obtain ⟨r, c, ⟨y, x⟩, hr, hc, hy, hx⟩ := a
  dsimp only [addr, loc]
  dsimp at hy hx
  congr 1 <;> try omega
  rw [Prod.ext_iff]
  omega

private theorem read_loc (a : Address h w) :
    (entry (board h w g) (loc g a)).1 = number w a.r a.c (room a.p) ∧
    ((entry (board h w g) (loc g a)).2 = true ↔ Mark w g a.r a.c a.p) := by
  have hu (u : Cell (board h w g)) : entry (board h w g) u = square w g u.1 u.2 := by
    have hy := u.1.isLt.trans_eq height
    have hx := u.2.isLt.trans_eq (width (by omega))
    simp [entry, board, List.getD_eq_getElem?_getD, hx, hy]
  rw [hu]
  simp only [square, decide_eq_true_eq]
  change number w (addr (loc g a)).r (addr (loc g a)).c (room (addr (loc g a)).p) = _ ∧
    (Mark w g (addr (loc g a)).r (addr (loc g a)).c (addr (loc g a)).p ↔ _)
  rw [addr_loc]
  exact ⟨rfl, Iff.rfl⟩

private theorem number_at (u : Cell (board h w g)) :
    (entry (board h w g) u).1 = number w (addr u).r (addr u).c (room (addr u).p) := by
  simpa only [loc_addr] using (read_loc (g := g) (addr u)).1

private theorem same_room {r c k : ℕ} (hc : c < w) (hk : k < 10)
    (u : Cell (board h w g)) (hu : (entry (board h w g) u).1 = number w r c k) :
    (addr u).r = r ∧ (addr u).c = c ∧ room (addr u).p = k :=
  num_inj (addr u).hc hc (site_spec _ (addr u).hp).1 hk ((number_at u).symm.trans hu)

private theorem joined {r c k : ℕ} (hr : r < h) (hc : c < w) (hk : k < 10) :
    ((grid (rows (board h w g)) (cols (board h w g))).induce
      {u | (entry (board h w g) u).1 = number w r c k}).Connected := by
  let S := {u | (entry (board h w g) u).1 = number w r c k}
  let G := (grid (rows (board h w g)) (cols (board h w g))).induce S
  let cell (p : Pos) (hp : Inside p) (he : room p = k) : S :=
    ⟨loc g ⟨r, c, p, hr, hc, hp⟩, (read_loc _).1.trans (congrArg (number w r c) he)⟩
  let z := cell (home k) (home_spec k hk).1 (home_spec k hk).2
  have reach (p : Pos) (hp : Inside p) (he : room p = k) : G.Reachable (cell p hp he) z := by
    induction hn : depth p using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      rcases (site_spec p hp).2.2 with h0 | ⟨hq, eq, ha, hl⟩
      · rw [he] at h0
        subst p
        exact .refl _
      · have hadj : G.Adj (cell p hp he) (cell (parentSite p) hq (eq.trans he)) := by
          simp only [G, SimpleGraph.induce_adj, grid, SimpleGraph.boxProd_adj,
            SimpleGraph.pathGraph_adj, cell, loc, Fin.ext_iff]
          unfold adjacent at ha
          omega
        exact hadj.reachable.trans (ih _ (hl.trans_eq hn) _ hq (eq.trans he) rfl)
  have reach' (u : S) : G.Reachable u z := by
    obtain ⟨ey, ex, e⟩ := same_room hc hk u.val u.property
    have eq : u = cell (addr u.val).p (addr u.val).hp e := by
      apply Subtype.ext
      refine (loc_addr u.val).symm.trans (congrArg (loc g) ?_)
      generalize addr u.val = a at ey ex e ⊢
      cases a
      dsimp at ey ex
      subst_vars
      rfl
    rw [eq]
    exact reach _ (addr u.val).hp e
  have : Nonempty S := ⟨z⟩
  exact SimpleGraph.Connected.mk fun u v => (reach' u).trans (reach' v).symm

private theorem board_wf (hh : 0 < h) (hw : 0 < w) : WellFormed (board h w g) := by
  refine ⟨by rw [height]; omega, by rw [width hh]; omega, ?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hrow
    rw [width hh, List.length_map, List.length_range]
  · intro row hrow e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hy hx
    exact num_lt (h := h) (w := w) (r := y / 12) (c := x / 12) (by omega) (by omega)
      (site_spec (y % 12, x % 12) (by unfold Inside; dsimp; omega)).1
  · intro n hn
    obtain ⟨r, hr, c, hc, k, hk, rfl⟩ := split_num (h := h) hw hn
    exact joined hr hc hk

/-! ### Local rules and their physical realization -/

private def Single (b : Pos → Prop) (k : ℕ) : Prop :=
  ∃ p, Inside p ∧ room p = k ∧ b p ∧ ∀ q, Inside q → room q = k → b q → q = p

private structure Legal (h w : ℕ) (g : Gate) (b : Ink) : Prop where
  marks : ∀ r < h, ∀ c < w, ∀ p, Inside p → b r c p → Mark w g r c p
  one : ∀ r < h, ∀ c < w, ∀ k < 10, Single (b r c) k

private theorem Legal.pin {b : Ink} (hb : Legal h w g b) {r c : ℕ} (hr : r < h) (hc : c < w)
    (k : ℕ) (hl : 4 ≤ k) (hk : k < 10) : b r c (home k) := by
  obtain ⟨p, hp, he, h', _⟩ := hb.one _ hr _ hc _ hk
  have hq := (site_spec p hp).2.1 (by omega)
  rw [he] at hq
  exact hq ▸ h'

private structure Contacts (h w : ℕ) (b : Ink) : Prop where
  west : ∀ r < h, ∀ c < w, b r c (6, 5) → ¬b r c (5, 6)
  north : ∀ r < h, ∀ c < w, b r c (5, 5) → ¬b r c (6, 6)
  pos : ∀ r < h, ∀ c < w, b r c (1, 3) → ¬b r c (1, 5)
  neg : ∀ r < h, ∀ c < w, b r c (11, 3) → ¬b r c (11, 5)
  across : ∀ r < h, ∀ c, c + 1 < w → b r c (5, 11) → ¬b r (c + 1) (5, 1)
  down : ∀ r, r + 1 < h → ∀ c < w, b r c (11, 5) → ¬b (r + 1) c (1, 5)

private def blot (b : Ink) (a : Address h w) := b a.r a.c a.p
private def paint (g : Gate) (b : Ink) (h w : ℕ) := {u : Cell (board h w g) | blot b (addr u)}

private def aligned (a d e : Address h w) : Prop :=
  line (a.r * 12 + a.p.1, a.c * 12 + a.p.2) (d.r * 12 + d.p.1, d.c * 12 + d.p.2)
    (e.r * 12 + e.p.1, e.c * 12 + e.p.2)

private def Ban (h w : ℕ) (b : Ink) := ∀ a d e : Address h w,
  aligned a d e →
  b a.r a.c a.p → b d.r d.c d.p → b e.r e.c e.p → False

private theorem read_ink {B : Set (Cell (board h w g))} (hs : Solves (board h w g) B) :
    ∃ b, Legal h w g b ∧ Ban h w b := by
  let b : Ink := fun r c p => ∃ (hr : r < h) (hc : c < w) (hp : Inside p),
    loc g ⟨r, c, p, hr, hc, hp⟩ ∈ B
  have mem (a : Address h w) : b a.r a.c a.p ↔ loc g a ∈ B := by
    exact ⟨fun ⟨_, _, _, h'⟩ => h', fun h' => ⟨a.hr, a.hc, a.hp, h'⟩⟩
  have legal : Legal h w g b := by
    constructor
    · intro r hr c hc p hp hb
      let a : Address h w := ⟨r, c, p, hr, hc, hp⟩
      exact (read_loc a).2.mp (hs.1 _ ((mem a).mp hb))
    · intro r hr c hc k hk
      obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hs.2.1 _ (num_lt hr hc hk))
      obtain ⟨⟨hB, hu⟩, uniq⟩ := Set.eq_singleton_iff_unique_mem.mp hu
      obtain ⟨er, ec, ek⟩ := same_room hc hk u hu
      refine ⟨_, (addr u).hp, ek, ?_, ?_⟩
      · rw [← er, ← ec, mem, loc_addr]
        exact hB
      · intro q hq he hb
        let a : Address h w := ⟨r, c, q, hr, hc, hq⟩
        have e := uniq (loc g a) ⟨(mem a).mp hb,
          (read_loc a).1.trans (congrArg (number w r c) he)⟩
        rw [← e, addr_loc]
  refine ⟨b, legal, ?_⟩
  have ban (a d e : Address h w) (hl : Consecutive (loc g a) (loc g d) (loc g e))
      (ha : b a.r a.c a.p) (hd : b d.r d.c d.p) (he : b e.r e.c e.p) : False := by
    have h₁ := (mem a).mp ha
    have h₂ := (mem d).mp hd
    have h₃ := (mem e).mp he
    exact hs.2.2 _ _ _ hl (hs.1 _ h₁) (hs.1 _ h₂) (hs.1 _ h₃) (.inl ⟨h₁, h₂, h₃⟩)
  intro a d e hline
  exact ban a d e (by simpa only [Consecutive, Fin.ext_iff, loc, aligned, line] using hline)

private theorem from_board {B : Set (Cell (board h w g))} (hs : Solves (board h w g) B) :
    ∃ b, Legal h w g b ∧ Contacts h w b := by
  obtain ⟨b, legal, ban⟩ := read_ink hs
  refine ⟨b, legal, ?_⟩
  constructor
  · intro r hr c hc a d
    exact ban ⟨r, c, (4, 7), hr, hc, by decide⟩ ⟨r, c, (5, 6), hr, hc, by decide⟩
      ⟨r, c, (6, 5), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_assoc])
      (legal.pin hr hc 5 (by decide) (by decide)) d a
  · intro r hr c hc a d
    exact ban ⟨r, c, (4, 4), hr, hc, by decide⟩ ⟨r, c, (5, 5), hr, hc, by decide⟩
      ⟨r, c, (6, 6), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_assoc])
      (legal.pin hr hc 4 (by decide) (by decide)) a d
  · intro r hr c hc a d
    exact ban ⟨r, c, (1, 3), hr, hc, by decide⟩ ⟨r, c, (1, 4), hr, hc, by decide⟩
      ⟨r, c, (1, 5), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_assoc]) a
      (legal.pin hr hc 6 (by decide) (by decide)) d
  · intro r hr c hc a d
    exact ban ⟨r, c, (11, 3), hr, hc, by decide⟩ ⟨r, c, (11, 4), hr, hc, by decide⟩
      ⟨r, c, (11, 5), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_assoc]) a
      (legal.pin hr hc 7 (by decide) (by decide)) d
  · intro r hr c hc a d
    exact ban ⟨r, c, (5, 11), hr, Nat.lt_of_succ_lt hc, by decide⟩
      ⟨r, c + 1, (5, 0), hr, hc, by decide⟩
      ⟨r, c + 1, (5, 1), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_mul, Nat.add_assoc]) a
      (legal.pin hr hc 8 (by decide) (by decide)) d
  · intro r hr c hc a d
    exact ban ⟨r, c, (11, 5), Nat.lt_of_succ_lt hr, hc, by decide⟩
      ⟨r + 1, c, (0, 5), hr, hc, by decide⟩
      ⟨r + 1, c, (1, 5), hr, hc, by decide⟩ (by simp [aligned, line, Nat.add_mul, Nat.add_assoc]) a
      (legal.pin hr hc 9 (by decide) (by decide)) d

private def Possible (p : Pos) : Prop :=
  4 ≤ room p ∨ p = (5, 1) ∨ p = (6, 5) ∨ p = (1, 3) ∨ p = (11, 3) ∨ p = (5, 11) ∨
  p = (5, 6) ∨ p = (1, 5) ∨ p = (5, 5) ∨ p = (11, 5) ∨ p = (6, 6)

private instance instDecPossible (p : Pos) : Decidable (Possible p) := by
  unfold Possible; infer_instance

private theorem possible {r c : ℕ} {p : Pos} (hm : Mark w g r c p) : Possible p := by
  unfold Mark at hm
  unfold Possible
  tauto

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 4000000 in
-- Check the four directions modulo the tile size. No assumption about neighboring gates is needed.
private theorem starts : ∀ a b : Fin 12,
    let y := a.val
    let x := b.val
    Possible (y, x) →
    (Possible (y, (x + 1) % 12) → Possible (y, (x + 2) % 12) →
      (y = 1 ∧ x = 3) ∨ (y = 11 ∧ x = 3) ∨ (y = 5 ∧ x = 11)) ∧
    (Possible ((y + 1) % 12, x) → Possible ((y + 2) % 12, x) → y = 11 ∧ x = 5) ∧
    (Possible ((y + 1) % 12, (x + 1) % 12) → Possible ((y + 2) % 12, (x + 2) % 12) →
      y = 4 ∧ x = 4) ∧
    (Possible ((y + 1) % 12, (x + 11) % 12) → Possible ((y + 2) % 12, (x + 10) % 12) →
      y = 4 ∧ x = 7) := by decide +kernel

private def Mixed (A B C : Prop) := ¬ ((A ∧ B ∧ C) ∨ (¬A ∧ ¬B ∧ ¬C))

private theorem first_pin {A B C : Prop} (ha : A) (h : B → ¬C) : Mixed A B C :=
  fun e => e.elim (fun t => h t.2.1 t.2.2) (fun t => t.1 ha)

private theorem middle_pin {A B C : Prop} (hb : B) (h : A → ¬C) : Mixed A B C :=
  fun e => e.elim (fun t => h t.1 t.2.2) (fun t => t.2.1 hb)

set_option maxHeartbeats 2400000 in
-- Recover tile indices and offsets in each of the six possible triples.
private theorem mixed {b : Ink} (hb : Legal h w g b) (hc : Contacts h w b)
    (a d e : Address h w) (ht : Consecutive (loc g a) (loc g d) (loc g e))
    (ha : Possible a.p) (hd : Possible d.p) (he : Possible e.p) :
    Mixed (blot b a) (blot b d) (blot b e) := by
  rcases a with ⟨r, c, ⟨y, x⟩, hr, hw, hy, hx⟩
  rcases d with ⟨u, v, ⟨j, k⟩, hu, hv, hj, hk⟩
  rcases e with ⟨m, n, ⟨t, l⟩, hm, hn, ht', hl⟩
  dsimp only at hy hx hj hk ht' hl ha hd he
  simp only [Consecutive, Fin.ext_iff, loc] at ht
  dsimp only [blot]
  have start := starts ⟨y, hy⟩ ⟨x, hx⟩ ha
  dsimp only at start
  obtain ⟨f, s, q, z⟩ := start
  rcases ht with H | H | H | H
  · have J : j = y ∧ k = (x + 1) % 12 ∧ t = y ∧ l = (x + 2) % 12 := by omega
    rw [J.1, J.2.1] at hd
    rw [J.2.2.1, J.2.2.2] at he
    rcases f hd he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        r = u ∧ c = v ∧ j = 1 ∧ k = 4 ∧ u = m ∧ v = n ∧ t = 1 ∧ l = 5 := by omega
      exact middle_pin (hb.pin hr hw 6 (by decide) (by decide)) (hc.pos _ hr _ hw)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        r = u ∧ c = v ∧ j = 11 ∧ k = 4 ∧ u = m ∧ v = n ∧ t = 11 ∧ l = 5 := by omega
      exact middle_pin (hb.pin hr hw 7 (by decide) (by decide)) (hc.neg _ hr _ hw)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        r = u ∧ v = c + 1 ∧ j = 5 ∧ k = 0 ∧ u = m ∧ n = c + 1 ∧ t = 5 ∧ l = 1 := by omega
      exact middle_pin (hb.pin hr hv 8 (by decide) (by decide)) (hc.across _ hr _ hv)
  · have J : j = (y + 1) % 12 ∧ k = x ∧ t = (y + 2) % 12 ∧ l = x := by omega
    rw [J.1, J.2.1] at hd
    rw [J.2.2.1, J.2.2.2] at he
    obtain ⟨rfl, rfl⟩ := s hd he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      u = r + 1 ∧ c = v ∧ j = 0 ∧ k = 5 ∧ m = r + 1 ∧ v = n ∧ t = 1 ∧ l = 5 := by omega
    exact middle_pin (hb.pin hu hw 9 (by decide) (by decide)) (hc.down _ hu _ hw)
  · have J : j = (y + 1) % 12 ∧ k = (x + 1) % 12 ∧ t = (y + 2) % 12 ∧ l = (x + 2) % 12 := by omega
    rw [J.1, J.2.1] at hd
    rw [J.2.2.1, J.2.2.2] at he
    obtain ⟨rfl, rfl⟩ := q hd he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      r = u ∧ c = v ∧ j = 5 ∧ k = 5 ∧ u = m ∧ v = n ∧ t = 6 ∧ l = 6 := by omega
    exact first_pin (hb.pin hr hw 4 (by decide) (by decide)) (hc.north _ hr _ hw)
  · have J : j = (y + 1) % 12 ∧ k = (x + 11) % 12 ∧ t = (y + 2) % 12 ∧ l = (x + 10) % 12 := by omega
    rw [J.1, J.2.1] at hd
    rw [J.2.2.1, J.2.2.2] at he
    obtain ⟨rfl, rfl⟩ := z hd he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      r = u ∧ c = v ∧ j = 5 ∧ k = 6 ∧ u = m ∧ v = n ∧ t = 6 ∧ l = 5 := by omega
    exact first_pin (hb.pin hr hw 5 (by decide) (by decide))
      (fun hd he => hc.west _ hr _ hw he hd)

private theorem to_board {b : Ink} (hw : 0 < w) (hb : Legal h w g b) (hc : Contacts h w b) :
    NondangoFeasible (board h w g) := by
  refine ⟨paint g b h w, ?_, ?_, ?_⟩
  · intro u hu
    have h' := (read_loc (g := g) (addr u)).2.mpr
      (hb.marks _ (addr u).hr _ (addr u).hc _ (addr u).hp hu)
    rwa [loc_addr] at h'
  · intro n hn
    obtain ⟨r, hr, c, hcol, k, hk, rfl⟩ := split_num (h := h) hw hn
    obtain ⟨p, hp, e, h', hu⟩ := hb.one r hr c hcol k hk
    let a : Address h w := ⟨r, c, p, hr, hcol, hp⟩
    refine Set.ncard_eq_one.mpr ⟨loc g a, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨?_, (read_loc a).1.trans (congrArg (number w r c) e)⟩, ?_⟩⟩
    · change blot b (addr (loc g a))
      rw [addr_loc]; exact h'
    · rintro u ⟨hu', he⟩
      obtain ⟨er, ec, ek⟩ := same_room hcol hk u he
      have hmem : b (addr u).r (addr u).c (addr u).p := hu'
      rw [er, ec] at hmem
      have ep := hu _ (addr u).hp ek hmem
      refine (loc_addr u).symm.trans (congrArg (loc g) ?_)
      change addr u = ⟨r, c, p, hr, hcol, hp⟩
      generalize addr u = z at er ec ep ⊢
      cases z
      dsimp at er ec ep
      subst_vars
      rfl
  · intro u v t ht hu hv ht'
    have hm (x : Cell (board h w g)) (hx : (entry (board h w g) x).2 = true) :
        Possible (addr x).p := possible ((read_loc (g := g) (addr x)).2.mp (by rwa [loc_addr]))
    exact mixed hb hc (addr u) (addr v) (addr t) (by simpa only [loc_addr] using ht)
      (hm _ hu) (hm _ hv) (hm _ ht')

/-! ### Clause and variable signals -/

private def Hit (w : ℕ) (g : Gate) (r : ℕ) (A : ℕ → Prop) : Prop :=
  ∃ c < w, (g r c true ∧ A c) ∨ (g r c false ∧ ¬ A c)

private def Satisfied (h w : ℕ) (g : Gate) := ∃ A, ∀ r < h, Hit w g r A

private def Ordered (h w : ℕ) (g : Gate) :=
  ∀ r < h, ∀ s < h, ∀ c < w, g r c true → g s c false → r < s

private theorem wires {b : Ink} (hb : Legal h w g b) {r c : ℕ} (hr : r < h) (hc : c < w) :
    ((b r c (5, 1) ∧ 0 < c) ∨ b r c (6, 5) ∨
      (b r c (1, 3) ∧ g r c true) ∨ (b r c (11, 3) ∧ g r c false)) ∧
    ((b r c (5, 11) ∧ c + 1 < w) ∨ b r c (5, 6)) ∧
    (b r c (1, 5) ∨ b r c (5, 5)) ∧ (b r c (11, 5) ∨ b r c (6, 6)) := by
  have m (k : ℕ) (hk : k < 4) : ∃ p, b r c p ∧ room p = k ∧ Mark w g r c p := by
    obtain ⟨p, hp, he, h', _⟩ := hb.one r hr c hc k (by omega)
    exact ⟨p, h', he, hb.marks r hr c hc p hp h'⟩
  unfold Mark at m
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨p, h', he, hmark⟩ := m 0 (by decide)
    rcases hmark with hl | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | rfl | rfl |
      rfl | rfl <;> first | omega | contradiction | tauto
  · obtain ⟨p, h', he, hmark⟩ := m 1 (by decide)
    rcases hmark with hl | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | rfl | rfl |
      rfl | rfl <;> first | omega | contradiction | tauto
  · obtain ⟨p, h', he, hmark⟩ := m 2 (by decide)
    rcases hmark with hl | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | rfl | rfl |
      rfl | rfl <;> first | omega | contradiction | tauto
  · obtain ⟨p, h', he, hmark⟩ := m 3 (by decide)
    rcases hmark with hl | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | rfl | rfl |
      rfl | rfl <;> first | omega | contradiction | tauto

-- A selected positive gate forces the bottom circle in every subsequent tile of its column.
private theorem propagate {b : Ink} (hb : Legal h w g b) (hc : Contacts h w b)
    {r s c : ℕ} (hrs : r ≤ s) (hs : s < h) (hw : c < w) (hp : b r c (1, 3)) : b s c (11, 5) := by
  have step (j : ℕ) (hj : j < h) (hn : ¬ b j c (1, 5)) : b j c (11, 5) := by
    obtain ⟨_, _, hN, hS⟩ := wires hb hj hw
    exact hS.resolve_right (hc.north j hj c hw (hN.resolve_left hn))
  induction hrs with
  | refl => exact step r hs (hc.pos _ hs _ hw hp)
  | @step j _ ih => exact step _ hs (hc.down j hs _ hw (ih (by omega)))

-- If a row has no witness, the rightmost port of each tile must be black, even at the
-- boundary where that port is absent.
private theorem extract {b : Ink} (hb : Legal h w g b) (hc : Contacts h w b)
    (hw : 0 < w) (ho : Ordered h w g) : Satisfied h w g := by
  let A := fun c => ∃ r < h, b r c (1, 3) ∧ g r c true
  refine ⟨A, fun r hr => ?_⟩
  by_contra hn
  have go (c : ℕ) (hcol : c < w) : b r c (5, 11) ∧ c + 1 < w := by
    induction c with
    | zero | succ c ih =>
      obtain ⟨W, E, _⟩ := wires hb hr hcol
      apply E.resolve_right
      apply hc.west _ hr _ hcol
      rcases W with ⟨h', hlt⟩ | h' | ⟨h', hg⟩ | ⟨h', hg⟩
      · first | omega | exact absurd h' (hc.across _ hr _ hcol (ih (by omega)).1)
      · exact h'
      · exact absurd ⟨_, hcol, Or.inl ⟨hg, r, hr, h', hg⟩⟩ hn
      · apply False.elim
        apply hn
        refine ⟨_, hcol, Or.inr ⟨hg, ?_⟩⟩
        rintro ⟨s, hs, hp, ht⟩
        exact hc.neg _ hr _ hcol h' (propagate hb hc (ho _ hs _ hr _ hcol ht hg).le hr hcol hp)
  have last := (go (w - 1) (by omega)).2
  omega

-- With a witness at column d, use the right ends before d and the left ends after it.
open Classical in
private noncomputable def pick (d : ℕ) (a : Prop) (c k : ℕ) : Pos :=
  if k = 0 then
    if c < d then (6, 5) else if c = d then (if a then (1, 3) else (11, 3)) else (5, 1)
  else if k = 1 then (if c < d then (5, 11) else (5, 6))
  else if k = 2 then (if a then (5, 5) else (1, 5))
  else if k = 3 then (if a then (11, 5) else (6, 6))
  else home k

private theorem pick_spec {r d c : ℕ} {A : ℕ → Prop} (hd : d < w)
    (h : (g r d true ∧ A d) ∨ (g r d false ∧ ¬A d)) (k : ℕ) (hk : k < 10) :
    let p := pick d (A c) c k
    Inside p ∧ room p = k ∧ Mark w g r c p := by
  classical
  by_cases he : 4 ≤ k
  · have hp : pick d (A c) c k = home k := by unfold pick; split_ifs <;> first | rfl | omega
    rw [hp]
    exact ⟨(home_spec k hk).1, (home_spec k hk).2, Or.inl (by rw [(home_spec k hk).2]; exact he)⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rcases lt_trichotomy c d with hlt | rfl | hgt
    · simp [pick, hlt, Mark, room, Inside]
    · rcases h with ⟨hg, ha⟩ | ⟨hg, ha⟩ <;> simp [pick, ha, hg, Mark, room, Inside]
    · simp [pick, hgt.ne', Nat.not_lt.mpr hgt.le, Mark, room, Inside, Nat.zero_le d |>.trans_lt hgt]
  · by_cases hlt : c < d
    · simp [pick, hlt, Mark, room, Inside, show c + 1 < w by omega]
    · simp [pick, hlt, Mark, room, Inside]
  · by_cases ha : A c <;> simp [pick, ha, Mark, room, Inside]
  · by_cases ha : A c <;> simp [pick, ha, Mark, room, Inside]

private theorem realize (hs : Satisfied h w g) : ∃ b, Legal h w g b ∧ Contacts h w b := by
  classical
  obtain ⟨A, ha⟩ := hs
  let d := fun r => if hr : r < h then (ha r hr).choose else 0
  let f := fun r c k => pick (d r) (A c) c k
  let b : Ink := fun r c p => f r c (room p) = p
  have spec (r c : ℕ) (hr : r < h) (k : ℕ) (hk : k < 10) :
      Inside (f r c k) ∧ room (f r c k) = k ∧ Mark w g r c (f r c k) := by
    simp only [f, d, dite_eq_left hr]
    exact pick_spec (A := A) (ha r hr).choose_spec.1 (ha r hr).choose_spec.2 k hk
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro r hr c _ p hp he
    exact he ▸ (spec r c hr _ (site_spec p hp).1).2.2
  · intro r hr c _ k hk
    obtain ⟨hp, he, _⟩ := spec r c hr k hk
    refine ⟨_, hp, he, ?_, ?_⟩
    · unfold b; rw [he]
    · intro q _ eq hq
      unfold b at hq
      rw [eq] at hq
      exact hq.symm
  constructor
  · intro r _ c _
    change pick (d r) (A c) c 0 = (6, 5) → pick (d r) (A c) c 1 ≠ (5, 6)
    simp [pick]
    split_ifs <;> simp
  · intro r _ c _
    change pick (d r) (A c) c 2 = (5, 5) → pick (d r) (A c) c 3 ≠ (6, 6)
    by_cases h' : A c <;> simp [pick, h']
  · intro r _ c _
    change pick (d r) (A c) c 0 = (1, 3) → pick (d r) (A c) c 2 ≠ (1, 5)
    by_cases e : A c
    · simp [pick, e]
    · simp [pick, e]
      split_ifs <;> simp
  · intro r _ c _
    change pick (d r) (A c) c 0 = (11, 3) → pick (d r) (A c) c 3 ≠ (11, 5)
    by_cases e : A c
    · simp [pick, e]
      split_ifs <;> simp
    · simp [pick, e]
  · intro r _ c _
    change pick (d r) (A c) c 1 = (5, 11) → pick (d r) (A (c + 1)) (c + 1) 0 ≠ (5, 1)
    simp only [pick, ↓reduceIte, Nat.one_ne_zero]
    split_ifs <;> first | omega | simp
  · intro r _ c _
    change pick (d r) (A c) c 3 = (11, 5) → pick (d (r + 1)) (A c) c 2 ≠ (1, 5)
    by_cases h' : A c <;> simp [pick, h']

private theorem board_iff (hh : 0 < h) (hw : 0 < w) (ho : Ordered h w g) :
    WellFormed (board h w g) ∧ NondangoFeasible (board h w g) ↔ Satisfied h w g := by
  constructor
  · rintro ⟨_, B, hs⟩
    obtain ⟨b, hb, hc⟩ := from_board hs
    exact extract hb hc hw ho
  · intro hs
    obtain ⟨b, hb, hc⟩ := realize hs
    exact ⟨board_wf hh hw, to_board hw hb hc⟩

/-! ### A row for each monotone clause -/

open Cslib.Logic.LegacyPL

private abbrev Input := MonotoneThreeSat.MonotoneThreeSatInstance

-- Only the first column for a given variable has gates. This keeps the number of columns
-- bounded by the occurrence count even when the binary variable bound is large.
private def vars (i : Input) : List ℕ := i.1 :: i.2.flatten.map Prod.fst

private def Rep (l : List ℕ) (x c : ℕ) :=
  c < l.length ∧ l.getD c 0 = x ∧ ∀ j ∈ List.range l.length, j < c → ¬ l.getD j 0 = x

private theorem rep_exists {l : List ℕ} {x : ℕ} (hx : x ∈ l) : ∃ c, Rep l x c := by
  have h : ∃ c, c < l.length ∧ l.getD c 0 = x := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj]⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hlt e =>
    (Nat.find_min h hlt) ⟨List.mem_range.mp hj, e⟩⟩

private theorem rep_unique {l : List ℕ} {x c d : ℕ} (hc : Rep l x c) (hd : Rep l x d) : c = d := by
  rcases lt_trichotomy c d with h | h | h
  · exact absurd hc.2.1 (hd.2.2 c (List.mem_range.mpr hc.1) h)
  · exact h
  · exact absurd hd.2.1 (hc.2.2 d (List.mem_range.mpr hd.1) h)

private def positive (q : CNFClause) := q.all Prod.snd

-- A fresh positive unit clause keeps both dimensions positive on the empty formula.
private def clauses (i : Input) : CNF :=
  [(i.1, true)] :: (i.2.filter positive ++ i.2.filter (fun q => !positive q))

private def gate (i : Input) : Gate := fun r c t =>
  ∃ a ∈ (clauses i).getD r [], a.2 = t ∧ Rep (vars i) a.1 c

private theorem clauses_mem {i : Input} {q : CNFClause} :
    q ∈ clauses i ↔ q = [(i.1, true)] ∨ q ∈ i.2 := by
  by_cases e : positive q = true <;> simp [clauses, e]

private theorem row_mem {i : Input} {r : ℕ} (hr : r < (clauses i).length) :
    (clauses i).getD r [] ∈ clauses i := by
  rw [List.getD_eq_getElem _ _ hr]
  exact List.getElem_mem _

private theorem sign (i : Input) (hw : MonotoneThreeSat.WellFormed i) {r : ℕ}
    (hr : r < (clauses i).length) {a : ℕ × Bool} (ha : a ∈ (clauses i).getD r []) :
    a.2 = true ↔ r < (i.2.filter positive).length + 1 := by
  cases r with
  | zero => simp [clauses] at ha; simp [ha]
  | succ r =>
    let P := i.2.filter positive
    let N := i.2.filter (fun q => !positive q)
    change r + 1 < (P ++ N).length + 1 at hr
    have h := Nat.lt_of_succ_lt_succ hr
    change a ∈ ([(i.1, true)] :: (P ++ N)).getD (r + 1) [] at ha
    rw [List.getD_eq_getElem _ _ hr, List.getElem_cons_succ] at ha
    change a ∈ (P ++ N)[r] at ha
    change a.2 = true ↔ r + 1 < P.length + 1
    rw [Nat.succ_lt_succ_iff]
    by_cases he : r < P.length
    · rw [List.getElem_append_left he] at ha
      exact iff_of_true (List.all_eq_true.mp (List.mem_filter.mp
        (show P[r] ∈ P from List.getElem_mem he)).2 a ha) he
    · rw [List.getElem_append_right (Nat.le_of_not_lt he)] at ha
      have hn : r - P.length < N.length := by rw [List.length_append] at h; omega
      obtain ⟨hq, hneg⟩ := List.mem_filter.mp (show N[r - P.length] ∈ N from List.getElem_mem hn)
      refine iff_of_false ?_ he
      rcases (hw _ hq).2.2 with ht | hf
      · have hp : positive N[r - P.length] = true := List.all_eq_true.mpr ht
        simp [hp] at hneg
      · simp [hf a ha]

private theorem ordered (i : Input) (hw : MonotoneThreeSat.WellFormed i) :
    Ordered (clauses i).length (vars i).length (gate i) := by
  rintro r hr s hs c _ ⟨a, ha, he, _⟩ ⟨b, hb, hf, _⟩
  have h₁ := (sign i hw hr ha).mp he
  have h₂ := sign i hw hs hb
  rw [hf] at h₂
  exact h₁.trans_le (Nat.le_of_not_lt (fun h => Bool.false_ne_true (h₂.mpr h)))

private theorem source_iff (i : Input) (hw : MonotoneThreeSat.WellFormed i) :
    Satisfied (clauses i).length (vars i).length (gate i) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  classical
  constructor
  · rintro ⟨A, hA⟩
    let V := fun x => ∃ c, Rep (vars i) x c ∧ A c
    let l := List.ofFn fun x : Fin i.1 => decide (V x.val)
    refine ⟨l, List.length_ofFn, ?_⟩
    intro q hq
    obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp (clauses_mem.mpr (Or.inr hq))
    have he : (clauses i).getD r [] = q := by rwa [List.getD_eq_getElem _ _ hr]
    have read (a : ℕ × Bool) (ha : a ∈ q) : l.getD a.1 false = decide (V a.1) := by
      simp [l, List.getD_eq_getElem?_getD, (hw q hq).2.1 a ha]
    obtain ⟨c, _, hpos | hneg⟩ := hA r hr
    · obtain ⟨⟨a, ha, ht, hx⟩, hc⟩ := hpos
      rw [he] at ha
      refine ⟨a, ha, ?_⟩
      change l.getD a.1 false = a.2
      rw [read a ha, ht]
      exact decide_eq_true ⟨c, hx, hc⟩
    · obtain ⟨⟨a, ha, ht, hx⟩, hc⟩ := hneg
      rw [he] at ha
      refine ⟨a, ha, ?_⟩
      change l.getD a.1 false = a.2
      rw [read a ha, ht]
      apply decide_eq_false
      rintro ⟨d, hd, h'⟩
      exact hc ((rep_unique hd hx) ▸ h')
  · rintro ⟨l, _, hl⟩
    let A := fun c => (vars i).getD c 0 = i.1 ∨ l.getD ((vars i).getD c 0) false = true
    refine ⟨A, fun r hr => ?_⟩
    let q := (clauses i).getD r []
    rcases clauses_mem.mp (row_mem hr) with e | hq
    · obtain ⟨c, hc⟩ := rep_exists (show i.1 ∈ vars i by simp [vars])
      exact ⟨c, hc.1, Or.inl ⟨⟨(i.1, true), by rw [e]; simp, rfl, hc⟩, Or.inl hc.2.1⟩⟩
    · obtain ⟨a, ha, he⟩ := hl q hq
      have hv : a.1 ∈ vars i := List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, List.mem_flatten.mpr ⟨q, hq, ha⟩, rfl⟩)
      obtain ⟨c, hc⟩ := rep_exists hv
      change l.getD a.1 false = a.2 at he
      refine ⟨c, hc.1, ?_⟩
      cases ht : a.2 with
      | true => exact Or.inl ⟨⟨a, ha, ht, hc⟩, Or.inr (by rw [hc.2.1, he, ht])⟩
      | false =>
        refine Or.inr ⟨⟨a, ha, ht, hc⟩, ?_⟩
        unfold A
        rw [hc.2.1, he, ht]
        simp [(hw q hq).2.1 a ha |>.ne]

/-! ### Computing the reduction -/

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem testIf {p : A → Prop} [∀ a, Decidable (p a)] {f g : A → B}
    (hp : Tests p) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) := by
  refine (PolyRaw.ite hp hf hg).congr fun a => ?_
  simp

private theorem testLe {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Tests (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (Tests.lt hg hf).not

private theorem testFalse {f : A → Bool} (hf : PolyRaw f) : Tests (fun a => f a = false) := by
  simpa only [Bool.not_eq_true] using (Tests.flag hf).not

private theorem testBool {f g : A → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    Tests (fun a => f a = g a) := by
  refine (PolyRaw.boolOp (· == ·) hf hg).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

private theorem readMod {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem readFilter {l : A → List B} {f : B → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).filter f) := by
  have hs : PolyRaw (fun p : A × B => if f p.2 then [p.2] else []) :=
    PolyRaw.ite (PolyRaw.snd.comp hf) (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  refine (PolyRaw.listFlatMap (f := fun _ b => if f b then [b] else []) hl hs).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e, ih]

private theorem readTwelve {l : A → List B} (hl : PolyRaw l) :
    PolyRaw (fun a => List.range ((l a).length * 12)) := by
  have ht := PolyRaw.listFlatMap (f := fun _ _ => List.range 12) hl (PolyRaw.const _)
  refine (readRange ht).congr fun a => ?_
  simp [List.length_flatMap, List.map_const']

private theorem readClauses : PolyRaw clauses := by
  have hp : PolyRaw positive := by
    have h : Tests (fun q : CNFClause => ∀ a ∈ q, a.2 = true) := by
      apply Tests.all PolyRaw.id
      exact Tests.flag (PolyRaw.snd.comp PolyRaw.snd)
    refine PolyRaw.congr h fun q => ?_
    rw [Bool.eq_iff_iff]
    simp [positive]
  have hn : PolyRaw (fun q => !positive q) := PolyRaw.boolOp (fun b _ => !b) hp hp
  exact PolyRaw.cons (PolyRaw.singleton (PolyRaw.pair PolyRaw.fst (PolyRaw.const true)))
    (PolyRaw.append (readFilter PolyRaw.snd hp) (readFilter PolyRaw.snd hn))

private theorem readVars : PolyRaw vars := by
  unfold vars
  apply PolyRaw.cons PolyRaw.fst
  apply PolyRaw.listMap (readFlatten PolyRaw.snd)
  exact PolyRaw.snd.comp PolyRaw.fst

private theorem testGate {i : A → Input} {r c : A → ℕ} {t : A → Bool} (hi : PolyRaw i)
    (hr : PolyRaw r) (hc : PolyRaw c) (ht : PolyRaw t) :
    Tests (fun a => gate (i a) (r a) (c a) (t a)) := by
  unfold gate Rep
  have hl := hi.comp readVars
  apply Tests.ex (readGet (hi.comp readClauses) hr)
  refine Tests.and (testBool (readSnd PolyRaw.snd) (PolyRaw.fst.comp ht)) ?_
  have hv := (PolyRaw.fst (β := ℕ × Bool)).comp hl
  have hx := (PolyRaw.fst (β := ℕ × Bool)).comp hc
  refine Tests.and (Tests.lt hx (readLength hv)) (Tests.and
    (Tests.eq (readGet hv hx) (readFst PolyRaw.snd)) ?_)
  exact Tests.all (readRange hv) (Tests.imp (Tests.lt PolyRaw.snd (PolyRaw.fst.comp hx))
    (Tests.not (Tests.eq (readGet (PolyRaw.fst.comp hv) PolyRaw.snd)
      (readFst (readSnd PolyRaw.fst)))))

private theorem readRoom {p : A → Pos} (hp : PolyRaw p) : PolyRaw (fun a => room (p a)) := by
  simp only [room, Prod.ext_iff]
  with_reducible repeat' first
    | apply testIf | apply Tests.and | apply Tests.or | apply Tests.lt | apply Tests.eq
    | exact hp | apply PolyRaw.const | apply readFst | apply readSnd

private theorem readCount {i : A → Input} (hi : PolyRaw i) :
    PolyRaw (fun a => (vars (i a)).length) := readLength (hi.comp readVars)

set_option maxHeartbeats 900000 in
-- Each of the ten possible wire ends gives a separate test on the local coordinates.
private theorem readSquare {i : A → Input} {y x : A → ℕ} (hi : PolyRaw i)
    (hy : PolyRaw y) (hx : PolyRaw x) :
    PolyRaw (fun a => square (vars (i a)).length (gate (i a)) (y a) (x a)) := by
  unfold square number
  apply PolyRaw.pair
  · with_reducible repeat' first
      | exact hi | exact hy | exact hx | apply readCount | apply PolyRaw.const | apply readRoom
      | apply PolyRaw.natAdd | apply PolyRaw.natMul | apply PolyRaw.natDiv | apply readMod
      | apply PolyRaw.pair
  · change Tests _
    simp only [Mark, Prod.mk.injEq]
    with_reducible repeat' first
      | exact hi | exact hy | exact hx | apply readCount | apply PolyRaw.const | apply readRoom
      | apply Tests.and | apply Tests.or | apply Tests.eq | apply Tests.lt | apply testLe
      | apply testGate | apply PolyRaw.natAdd | apply PolyRaw.natDiv | apply readMod
      | apply PolyRaw.pair

private noncomputable def render (i : Input) :=
  board (clauses i).length (vars i).length (gate i)

private theorem readRender : PolyRaw render := by
  unfold render board
  refine PolyRaw.pair (PolyRaw.natMul (PolyRaw.natMul (readLength readClauses)
    (readLength readVars)) (PolyRaw.const _)) ?_
  apply PolyRaw.listMap (readTwelve readClauses)
  apply PolyRaw.listMap (readTwelve (PolyRaw.fst.comp readVars))
  exact readSquare (readFst PolyRaw.fst) (readSnd PolyRaw.fst) PolyRaw.snd

private theorem testInput : Tests MonotoneThreeSat.WellFormed := by
  unfold MonotoneThreeSat.WellFormed
  with_reducible repeat' first
    | apply Tests.and | apply Tests.or | apply Tests.all | apply Tests.eq | apply Tests.lt
    | apply Tests.flag | apply testFalse | exact PolyRaw.id | apply PolyRaw.const
    | apply readLength | apply readFst | apply readSnd

end

open Classical in
private noncomputable def convertInput (i : Input) : NondangoInstance :=
  if MonotoneThreeSat.WellFormed i then render i else (0, [])

private noncomputable def reduce (x : List Bool) :=
  bitEncode ((bitDecode (α := Input) x).elim (0, []) convertInput)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical Input := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  have hd : PolyDecodable Input := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  have h : PolyRaw convertInput := by
    classical
    exact testIf testInput readRender (PolyRaw.const _)
  exact (PolyRaw.decodeElim hc hd h (0, [])).comp Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduction : Cslib.CookLevin.PolyManyOneRed
    MonotoneThreeSat.monotoneThreeSatDec nondangoDec := by
  classical
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  have bad : ¬ WellFormed (0, []) := fun h => Nat.lt_irrefl _ h.1
  rw [Bool.eq_iff_iff]
  cases e : bitDecode (α := Input) x with
  | none => simp [MonotoneThreeSat.monotoneThreeSatDec, nondangoDec, reduce, e, bad]
  | some i =>
    by_cases hw : MonotoneThreeSat.WellFormed i
    · have good := board_iff (by simp [clauses] : 0 < (clauses i).length)
        (by simp [vars] : 0 < (vars i).length) (ordered i hw)
      simp [MonotoneThreeSat.monotoneThreeSatDec, nondangoDec, reduce, e, convertInput, hw,
        render, good, source_iff i hw]
    · simp [MonotoneThreeSat.monotoneThreeSatDec, nondangoDec, reduce, e, convertInput, hw, bad]

/-- **NONDANGO is NP-complete.** Source: Ruangwises (2023), Theorem 1. -/
public theorem nondango_npComplete :
    nondangoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L nondangoDec :=
  ⟨nondango_mem_NP, fun L hL => Cslib.Complexity.PolyManyOneRed.trans
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL) reduction⟩

end MetaMathlibExt.Complexity.NPComplete.Nondango
