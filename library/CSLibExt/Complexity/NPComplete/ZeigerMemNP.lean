/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeigerDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# ZEIGER belongs to NP

The certificate gives both dimensions with their index lists, a strict upper bound on the
values, and a grid of pairs `(value, list)`. The list at each cell must be nonempty, strictly
increasing and of length `value`. The verifier checks both inclusions between its entries and
the values seen along the arrow. The two index lists let the same nested frame loop quantify
over all cells in each of these checks. Only the addressed fields of the certificate matter;
the input, in contrast, must decode in full.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Zeiger

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks unframeBits unframeBits_encode)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise natLtRaw natLtRaw_eq
  length_encode_list_le)

private abbrev Pos (i : ZeigerInstance) := Fin (rows i) × Fin (cols i)

-- Only the first field needs a frame; the rest is read as a single suffix.
private def pack (field rest : Bits) : Bits := delimit field ++ rest

private def coord {i : ZeigerInstance} (p : Pos i) :=
  pack (encodeNat p.1.val) (encodeNat p.2.val)

-- Compare each entry with its successor, using the strict upper bound as the last successor.
private def ordered (n l : Bits) : Bool :=
  (bitDecode (α := List ℕ) l).isSome && all2 natLtRaw [] l (afterFrame l ++ delimit n)

private theorem ordered_iff (n l : Bits) : ordered n l = true ↔
    ∃ L : List ℕ, bitDecode l = some L ∧ L ≠ [] ∧ L.Pairwise (· < ·) ∧
      ∀ a ∈ L, a < decodeNat n := by
  cases h : bitDecode (α := List ℕ) l with
  | none => simp [ordered, h]
  | some L =>
    have hs : bitDecode (α := List ℕ) (afterFrame l ++ delimit n) =
        some (L.tail ++ [decodeNat n]) := by
      rw [decode_list_nat] at h ⊢
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [blocks_decode_sound hp]
      have he : afterFrame (ps.map delimit).flatten ++ delimit n =
          ((ps.tail ++ [n]).map delimit).flatten := by cases ps <;> simp
      rw [he, undelimitBlocks_flatten_delimit]
      simp [List.map_tail]
    have he : all2 natLtRaw [] l (afterFrame l ++ delimit n) = ascending id L (decodeNat n) :=
      all2_decode h hs fun _ _ _ _ hu hv => natLtRaw_eq [] hu hv
    simp [ordered, h, he, ascending_iff]

-- An axis is a binary size and a list of precisely the indices below it.
private def axisOk (a : Bits) :=
  frameCountEq (firstFrame a) (afterFrame a) && ordered (firstFrame a) (afterFrame a)

private def Axis (a : Bits) (n : ℕ) : Prop :=
  ∃ L : List ℕ, bitDecode (afterFrame a) = some L ∧ ∀ v, v ∈ L ↔ v < n

private theorem axis_sound {a : Bits} (h : axisOk a = true) :
    0 < decodeNat (firstFrame a) ∧ Axis a (decodeNat (firstFrame a)) := by
  obtain ⟨hc, ho⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨L, hl, hn, hp, hb⟩ := (ordered_iff _ _).mp ho
  rw [frameCountEq_decode hl, decide_eq_true_eq] at hc
  exact ⟨hc ▸ List.length_pos_iff.mpr hn, L, hl,
    fun v => ⟨hb v, mem_of_pairwise hp hb hc⟩⟩

private def axisOf (n : ℕ) := pack (encodeNat n) (bitEncode (List.range n))

private theorem axis_complete {n : ℕ} (hn : 0 < n) : axisOk (axisOf n) = true := by
  simp only [axisOk, axisOf, pack, firstFrame_delimit, afterFrame_delimit,
    frameCountEq_decode (bitDecode_bitEncode _), List.length_range, decode_encodeNat,
    decide_true, Bool.true_and, ordered_iff, bitDecode_bitEncode, Option.some.injEq]
  exact ⟨List.range n, rfl, List.ne_nil_of_length_pos (by simpa using hn),
    List.pairwise_lt_range, fun _ h => List.mem_range.mp h⟩

-- Normalize quantified naturals, so that even noncanonical input codes lead to the same lookup.
private def each (P : Bits → Bits → Bool) (c l : Bits) :=
  allF (fun k b => P k (normalizeNat b)) c l

private theorem each_iff {l : Bits} {L : List ℕ} (hl : bitDecode l = some L)
    (P : Bits → Bits → Bool) (c : Bits) :
    each P c l = true ↔ ∀ v ∈ L, P c (encodeNat v) = true := by
  rw [each, allF_decode hl (Q := fun v => P c (encodeNat v)), List.all_eq_true]
  intro b v hb
  rw [normalizeNat_eq_encode_decode, Option.some.inj hb]

private theorem axis_each {a : Bits} {n : ℕ} (ha : Axis a n) (P : Bits → Bits → Bool) (c : Bits) :
    each P c (afterFrame a) = true ↔ ∀ r : Fin n, P c (encodeNat r.val) = true := by
  obtain ⟨L, hl, hm⟩ := ha
  rw [each_iff hl]
  simp only [hm, Fin.forall_iff]

-- The context z is the input followed by the certificate, with the input framed.
private def rowAxis (z : Bits) := firstFrame (firstFrame (afterFrame z))
private def colAxis (z : Bits) := afterFrame (firstFrame (afterFrame z))
private def ceilingCode (z : Bits) := firstFrame (afterFrame (afterFrame z))

private def allCells (P : Bits → Bits → Bool) (z c : Bits) :=
  each (fun k r => each (fun u j => P (afterFrame u) (pack (firstFrame u) j))
    (pack r (afterFrame k)) (firstFrame k)) (pack (afterFrame (colAxis z)) c)
    (afterFrame (rowAxis z))

private def rowOk (m row : Bits) := frameCountEq m row &&
  allF (fun _ e => decide (decodeNat (firstFrame e) < 4)) [] row

private def shape (z : Bits) :=
  axisOk (rowAxis z) && axisOk (colAxis z) &&
    frameCountEq (firstFrame (rowAxis z)) (firstFrame z) &&
    allF rowOk (firstFrame (colAxis z)) (firstFrame z)

private structure Valid (i : ZeigerInstance) (z : Bits) : Prop where
  input : bitDecode (firstFrame z) = some i
  wf : WellFormed i
  row : Axis (rowAxis z) (rows i)
  col : Axis (colAxis z) (cols i)

private theorem allCells_iff {i : ZeigerInstance} {z : Bits} (h : Valid i z)
    (P : Bits → Bits → Bool) (c : Bits) :
    allCells P z c = true ↔ ∀ p : Pos i, P c (coord p) = true := by
  simp only [allCells, axis_each h.row, pack, firstFrame_delimit, afterFrame_delimit,
    axis_each h.col, Prod.forall, coord]

private theorem shape_iff {i : ZeigerInstance} {z : Bits} (hx : bitDecode (firstFrame z) = some i) :
    shape z = true ↔ axisOk (rowAxis z) = true ∧ axisOk (colAxis z) = true ∧
      rows i = decodeNat (firstFrame (rowAxis z)) ∧
      (∀ r ∈ i, r.length = decodeNat (firstFrame (colAxis z))) ∧
      ∀ r ∈ i, ∀ e ∈ r, e.1 < 4 := by
  let m := firstFrame (colAxis z)
  have hr : allF rowOk m (firstFrame z) = (i.all fun r =>
      decide (r.length = decodeNat m) && r.all fun e => decide (e.1 < 4)) := by
    apply allF_decode hx
    intro b r hb
    rw [rowOk, frameCountEq_decode hb]
    congr 1
    apply allF_decode hb
    rintro u ⟨a, b⟩ hu
    rw [Option.some.inj (decode_pair_fields hu).1]
  simp only [shape, frameCountEq_decode hx, hr, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, forall_and, and_assoc, rows, m]

private theorem valid_of_shape {i : ZeigerInstance} {z : Bits}
    (hx : bitDecode (firstFrame z) = some i) (hs : shape z = true) : Valid i z := by
  obtain ⟨ha, hb, hn, hm, hd⟩ := (shape_iff hx).mp hs
  obtain ⟨hr, hR⟩ := axis_sound ha
  obtain ⟨hc, hC⟩ := axis_sound hb
  rw [← hn] at hr hR
  have he : cols i = decodeNat (firstFrame (colAxis z)) := by
    cases i with
    | nil => exact False.elim (Nat.lt_irrefl 0 hr)
    | cons r rs => exact hm r (by simp)
  rw [← he] at hc hC hm
  exact ⟨hx, ⟨hr, hc, hm, hd⟩, hR, hC⟩

/-! ### Checking a single cell -/

private def lookup (g p : Bits) := frameAt (afterFrame p) (frameAt (firstFrame p) g)
-- Skip the input, axes and ceiling to read the cell's pair of value and ray list.
private def entry (z p : Bits) := lookup (afterFrame (afterFrame (afterFrame z))) p
private def value (z p : Bits) := firstFrame (entry z p)
private def seen (z p : Bits) := afterFrame (entry z p)
private def filling {i : ZeigerInstance} (z : Bits) (p : Pos i) := decodeNat (value z (coord p))

private theorem input_cell {i : ZeigerInstance} {z : Bits} (h : Valid i z) (p : Pos i) :
    bitDecode (lookup (firstFrame z) (coord p)) = some (cell i p) := by
  have hr : p.1.val < i.length := p.1.isLt
  have hc : p.2.val < i[p.1.val].length := by
    rw [h.wf.2.2.1 _ (List.getElem_mem hr)]
    exact p.2.isLt
  simp only [lookup, coord, pack, firstFrame_delimit, afterFrame_delimit, cell,
    List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]
  have hrow := frameAt_decode h.input (j := encodeNat p.1.val) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hrow
  simpa only [decode_encodeNat] using
    frameAt_decode hrow (j := encodeNat p.2.val) (by rwa [decode_encodeNat])

private def points (z p q : Bits) : Bool :=
  let d := decodeNat (firstFrame (lookup (firstFrame z) p))
  let r := decodeNat (firstFrame p)
  let c := decodeNat (afterFrame p)
  let u := decodeNat (firstFrame q)
  let v := decodeNat (afterFrame q)
  (decide (d = 0) && decide (v = c) && decide (u < r)) ||
    (decide (d = 1) && decide (u = r) && decide (c < v)) ||
    (decide (d = 2) && decide (v = c) && decide (r < u)) ||
    (decide (d = 3) && decide (u = r) && decide (v < c))

private theorem points_iff {i : ZeigerInstance} {z : Bits} (h : Valid i z) (p q : Pos i) :
    points z (coord p) (coord q) = true ↔ Ray i p q := by
  have hd : decodeNat (firstFrame (lookup (firstFrame z) (coord p))) = (cell i p).1 :=
    Option.some.inj (decode_pair_fields (input_cell h p)).1
  simp only [points, hd]
  simp only [coord, pack, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Ray, Fin.lt_def, Fin.ext_iff,
    and_assoc, or_assoc]

-- Every cell on the ray contributes a listed value.
private def covered (k q : Bits) :=
  let z := afterFrame k
  let p := firstFrame k
  !points z p q || anyF (fun a b => decide (decodeNat a = decodeNat b)) (value z q) (seen z p)

-- Each listed value actually occurs along the ray.
private def occurs (k b : Bits) :=
  !allCells (fun t q =>
    let z := afterFrame (afterFrame t)
    let p := firstFrame (afterFrame t)
    !(points z p q && decide (decodeNat (value z q) = decodeNat (firstFrame t))))
    (afterFrame k) (pack b k)

private def cellOk (z p : Bits) :=
  let a := afterFrame (lookup (firstFrame z) p)
  (decide (decodeNat a = 0) || decide (decodeNat (value z p) = decodeNat a)) &&
    ordered (ceilingCode z) (seen z p) && frameCountEq (value z p) (seen z p) &&
    allCells covered z (pack p z) && each occurs (pack p z) (seen z p)

open Classical in
private noncomputable def rayValues (i : ZeigerInstance) (v : Pos i → ℕ) (p : Pos i) :=
  (Finset.univ.filter fun q => Ray i p q).image v

private theorem mem_rayValues {i : ZeigerInstance} {v : Pos i → ℕ} {p : Pos i} {a : ℕ} :
    a ∈ rayValues i v p ↔ ∃ q, Ray i p q ∧ v q = a := by
  simp [rayValues]

private theorem occurs_iff {i : ZeigerInstance} {z : Bits} (h : Valid i z) (p : Pos i) (a : ℕ) :
    occurs (pack (coord p) z) (encodeNat a) = true ↔ a ∈ rayValues i (filling z) p := by
  simp only [occurs, pack, afterFrame_delimit, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    allCells_iff h, firstFrame_delimit, decode_encodeNat, Bool.and_eq_true, points_iff h,
    decide_eq_true_eq, not_forall, not_not, mem_rayValues, filling]

private theorem covered_iff {i : ZeigerInstance} {z : Bits} (h : Valid i z) (p : Pos i)
    {L : List ℕ} (hl : bitDecode (seen z (coord p)) = some L) :
    allCells covered z (pack (coord p) z) = true ↔ ∀ q, Ray i p q → filling z q ∈ L := by
  rw [allCells_iff h]
  apply forall_congr'
  intro q
  simp only [covered, pack, afterFrame_delimit, firstFrame_delimit, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, points_iff h]
  rw [anyF_decode hl (Q := fun a => decide (filling z q = a)) fun _ _ hb => by
    rw [Option.some.inj hb]; rfl]
  simp [or_iff_not_imp_left]

private theorem cellOk_iff {i : ZeigerInstance} {z : Bits} (h : Valid i z) (p : Pos i) :
    cellOk z (coord p) = true ↔
      ((cell i p).2 ≠ 0 → filling z p = (cell i p).2) ∧
      ∃ L : List ℕ, bitDecode (seen z (coord p)) = some L ∧ L ≠ [] ∧ L.Pairwise (· < ·) ∧
        (∀ a ∈ L, a < decodeNat (ceilingCode z)) ∧ L.length = filling z p ∧
          L.toFinset = rayValues i (filling z) p := by
  have ha := Option.some.inj (decode_pair_fields (input_cell h p)).2
  simp only [cellOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ha, ordered_iff,
    and_assoc, or_iff_not_imp_left]
  constructor
  · rintro ⟨hg, ⟨L, hl, hn, hp, hb⟩, hc, ht, ho⟩
    rw [frameCountEq_decode hl, decide_eq_true_eq] at hc
    rw [each_iff hl] at ho
    refine ⟨hg, L, hl, hn, hp, hb, hc, ?_⟩
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun ha' => (occurs_iff h p a).mp (ho a ha'), fun hm => ?_⟩
    obtain ⟨q, hr, rfl⟩ := mem_rayValues.mp hm
    exact (covered_iff h p hl).mp ht q hr
  · rintro ⟨hg, L, hl, hn, hp, hb, hc, he⟩
    rw [frameCountEq_decode hl, decide_eq_true_eq, covered_iff h p hl, each_iff hl]
    refine ⟨hg, ⟨L, hl, hn, hp, hb⟩, hc, fun q hq => ?_, fun a hm => ?_⟩
    · rw [← List.mem_toFinset, he]
      exact mem_rayValues.mpr ⟨q, hq, rfl⟩
    · rw [occurs_iff h, ← he, List.mem_toFinset]
      exact hm

private def verifyGrid (q : Bits × Bits) :=
  let z := pack q.1 q.2
  (bitDecode (α := ZeigerInstance) q.1).isSome && shape z && allCells cellOk z z

private theorem sound {x w : Bits} {i : ZeigerInstance} (hx : bitDecode x = some i)
    (hv : verifyGrid (x, w) = true) : WellFormed i ∧ ZeigerFeasible i := by
  let z := pack x w
  simp only [verifyGrid, Bool.and_eq_true] at hv
  obtain ⟨⟨-, hs⟩, hall⟩ := hv
  have h := valid_of_shape (i := i) (z := z) (by simp [z, pack, hx]) hs
  have hc (p : Pos i) := (cellOk_iff h p).mp ((allCells_iff h cellOk z).mp hall p)
  refine ⟨h.wf, filling z, fun p => ?_, fun p => (hc p).1, fun p => ?_⟩
  · obtain ⟨L, -, hn, -, -, he, -⟩ := (hc p).2
    exact he ▸ List.length_pos_iff.mpr hn
  · obtain ⟨L, -, -, hp, -, he, hs⟩ := (hc p).2
    change filling z p = (rayValues i (filling z) p).card
    rw [← hs, List.toFinset_card_of_nodup (hp.imp ne_of_lt), he]

/-! ### Polynomial time on the actual encodings -/

private theorem polyOrdered {n l : Bits → Bits} (hn : IsPolyTime n) (hl : IsPolyTime l) :
    IsPolyTime fun s => ordered (n s) (l s) := by
  have hlt : IsPolyTime fun s =>
      natLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (polyDecodable_list polyDecodable_nat _ hl)
    (polyAll2 hlt (polyConst []) hl (StreamScan.polyAppend (hl.comp polyAfterFrame)
      (hn.comp StreamScan.polyDelimit)))

private theorem polyAxis {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun s => axisOk (a s) :=
  combine Bool.and (polyFrameCountEq (ha.comp polyFirstFrame) (ha.comp polyAfterFrame))
    (polyOrdered (ha.comp polyFirstFrame) (ha.comp polyAfterFrame))

private theorem polyShape {z : Bits → Bits} (hz : IsPolyTime z) :
    IsPolyTime fun s => shape (z s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hR := ((hz.comp hA).comp hF).comp hF
  have hC := ((hz.comp hA).comp hF).comp hA
  have he : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) < 4) :=
    polyNatLt (hA.comp hF) (polyConst (encodeNat 4))
  have hr : IsPolyTime fun s => rowOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq hF hA)
      (polyAllF (P := fun _ e => decide (decodeNat (firstFrame e) < 4)) he (polyConst []) hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyAxis hR) (polyAxis hC))
    (polyFrameCountEq (hR.comp hF) (hz.comp hF))) (polyAllF hr (hC.comp hF) (hz.comp hF))

private def PolyTest (P : Bits → Bits → Bool) : Prop :=
  ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b → IsPolyTime fun s => P (a s) (b s)

private theorem polyEach {P : Bits → Bits → Bool} (hp : PolyTest P) : PolyTest (each P) := by
  intro c l hc hl
  exact polyAllF (P := fun k b => P k (normalizeNat b)) (hp polyFirstFrame
    (polyAfterFrame.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)) hc hl

private theorem polyAllCells {P : Bits → Bits → Bool} (hp : PolyTest P) :
    PolyTest (allCells P) := by
  intro z c hz hc
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ht := (hz.comp hA).comp hF
  unfold allCells
  apply polyEach _ (polyPack ((ht.comp hA).comp hA) hc) ((ht.comp hF).comp hA)
  intro k r hk hr
  apply polyEach _ (polyPack hr (hk.comp hA)) (hk.comp hF)
  intro u j hu hj
  exact hp (hu.comp hA) (polyPack (hu.comp hF) hj)

private theorem polyLookup {g p : Bits → Bits} (hg : IsPolyTime g) (hp : IsPolyTime p) :
    IsPolyTime fun s => lookup (g s) (p s) :=
  polyFrameAt (hp.comp polyAfterFrame) (polyFrameAt (hp.comp polyFirstFrame) hg)

private theorem polyEntry {z p : Bits → Bits} (hz : IsPolyTime z) (hp : IsPolyTime p) :
    IsPolyTime fun s => entry (z s) (p s) :=
  polyLookup (((hz.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame) hp

private theorem polyPoints {z p q : Bits → Bits} (hz : IsPolyTime z) (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => points (z s) (p s) (q s) := by
  have hd := (polyLookup (hz.comp polyFirstFrame) hp).comp polyFirstFrame
  have hr := hp.comp polyFirstFrame
  have hc := hp.comp polyAfterFrame
  have hu := hq.comp polyFirstFrame
  have hv := hq.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and (combine Bool.and (polyNatEq hd (polyConst (encodeNat 0)))
      (polyNatEq hv hc)) (polyNatLt hu hr))
    (combine Bool.and (combine Bool.and (polyNatEq hd (polyConst (encodeNat 1)))
      (polyNatEq hu hr)) (polyNatLt hc hv)))
    (combine Bool.and (combine Bool.and (polyNatEq hd (polyConst (encodeNat 2)))
      (polyNatEq hv hc)) (polyNatLt hr hu)))
    (combine Bool.and (combine Bool.and (polyNatEq hd (polyConst (encodeNat 3)))
      (polyNatEq hu hr)) (polyNatLt hv hc))

private theorem polyCovered : PolyTest covered := by
  intro k q hk hq
  have hz := hk.comp polyAfterFrame
  have hp := hk.comp polyFirstFrame
  exact combine Bool.or (polyNotB (polyPoints hz hp hq))
    (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
      (polyNatEq polyFirstFrame polyAfterFrame) ((polyEntry hz hq).comp polyFirstFrame)
      ((polyEntry hz hp).comp polyAfterFrame))

private theorem polyOccurs : PolyTest occurs := by
  intro k b hk hb
  unfold occurs
  apply polyNotB
  apply polyAllCells _ (hk.comp polyAfterFrame) (polyPack hb hk)
  intro t q ht hq
  have hz := (ht.comp polyAfterFrame).comp polyAfterFrame
  exact polyNotB (combine Bool.and (polyPoints hz ((ht.comp polyAfterFrame).comp polyFirstFrame) hq)
    (polyNatEq ((polyEntry hz hq).comp polyFirstFrame) (ht.comp polyFirstFrame)))

private theorem polyCellOk : PolyTest cellOk := by
  intro z p hz hp
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := (polyLookup (hz.comp hF) hp).comp hA
  have hv := (polyEntry hz hp).comp hF
  have hl := (polyEntry hz hp).comp hA
  have hn := ((hz.comp hA).comp hA).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.or (polyNatEq ha (polyConst [])) (polyNatEq hv ha)) (polyOrdered hn hl))
    (polyFrameCountEq hv hl)) (polyAllCells polyCovered hz (polyPack hp hz)))
    (polyEach polyOccurs (polyPack hp hz) hl)

private theorem polyVerifyGrid : IsPolyTime verifyGrid := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hz := polyPack hx (polyAfterFrame.comp hu)
  have hi : PolyDecodable ZeigerInstance := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (polyShape hz))
    (polyAllCells polyCellOk hz hz)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifyGrid, pack]

/-! ### Constructing a short certificate -/

private noncomputable def recordOf {i : ZeigerInstance} (v : Pos i → ℕ) (p : Pos i) :=
  (v p, (rayValues i v p).sort)

private noncomputable def grid {i : ZeigerInstance} (v : Pos i → ℕ) :=
  List.ofFn fun r => List.ofFn fun c => recordOf v (r, c)

private noncomputable def certificate {i : ZeigerInstance} (v : Pos i → ℕ) :=
  pack (pack (axisOf (rows i)) (axisOf (cols i)))
    (pack (encodeNat (rows i * cols i + 1)) (bitEncode (grid v)))

private theorem lookup_grid {i : ZeigerInstance} (v : Pos i → ℕ) (p : Pos i) :
    bitDecode (lookup (bitEncode (grid v)) (coord p)) = some (recordOf v p) := by
  simp only [lookup, coord, pack, firstFrame_delimit, afterFrame_delimit]
  have hr := frameAt_decode (bitDecode_bitEncode (grid v)) (j := encodeNat p.1.val)
    (by simp [grid])
  simp only [grid, decode_encodeNat, List.getElem_ofFn, Fin.eta] at hr
  have hc := frameAt_decode hr (j := encodeNat p.2.val) (by simp)
  simpa only [grid, decode_encodeNat, List.getElem_ofFn, Fin.eta, Prod.mk.eta] using hc

private theorem value_bound {i : ZeigerInstance} {v : Pos i → ℕ}
    (he : ∀ p, v p = (rayValues i v p).card) (p : Pos i) : v p ≤ rows i * cols i := by
  classical
  rw [he, rayValues]
  exact Finset.card_image_le.trans (by simpa [Pos] using
    (Finset.card_le_univ (Finset.univ.filter fun q => Ray i p q)))

private theorem complete {x : Bits} {i : ZeigerInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {v : Pos i → ℕ} (hp : ∀ p, 0 < v p)
    (hg : ∀ p, (cell i p).2 ≠ 0 → v p = (cell i p).2)
    (he : ∀ p, v p = (rayValues i v p).card) : verifyGrid (x, certificate v) = true := by
  let z := pack x (certificate v)
  have hi : bitDecode (firstFrame z) = some i := by simp [z, pack, hx]
  have hs : shape z = true := by
    rw [shape_iff hi]
    simp only [rowAxis, colAxis, z, certificate, pack, firstFrame_delimit, afterFrame_delimit]
    refine ⟨axis_complete hw.1, axis_complete hw.2.1, ?_, ?_, hw.2.2.2⟩
    · simp [axisOf, pack]
    · simpa [axisOf, pack] using hw.2.2.1
  have h := valid_of_shape hi hs
  have ht (p : Bits) : entry z p = lookup (bitEncode (grid v)) p := by
    simp [entry, z, certificate, pack]
  have hf : filling (i := i) z = v := by
    funext p
    rw [filling, value, ht]
    exact Option.some.inj (decode_pair_fields (lookup_grid v p)).1
  simp only [verifyGrid, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  refine ⟨hs, (allCells_iff h cellOk z).mpr fun p => ?_⟩
  rw [cellOk_iff h, hf]
  have hl : (rayValues i v p).sort.length = v p := (Finset.length_sort _).trans (he p).symm
  refine ⟨hg p, (rayValues i v p).sort, ?_, List.ne_nil_of_length_pos (hl.symm ▸ hp p),
    (Finset.sortedLT_sort _).pairwise, ?_, hl, Finset.sort_toFinset _ _⟩
  · rw [seen, ht]
    exact (decode_pair_fields (lookup_grid v p)).2
  · intro a ha
    obtain ⟨q, -, rfl⟩ := mem_rayValues.mp ((Finset.mem_sort _).mp ha)
    simp only [ceilingCode, z, certificate, pack, afterFrame_delimit, firstFrame_delimit,
      decode_encodeNat]
    exact Nat.lt_succ_of_le (value_bound he q)

private theorem length_axis {n m : ℕ} (h : n ≤ m) :
    (axisOf n).length ≤ 2 * m + 1 + m * (2 * m + 1) := by
  have hl := bounded_nat_list_encode_length_le (List.range n) m (by simpa using h)
    (fun _ ha => (List.mem_range.mp ha).trans_le h)
  have hs : n.size ≤ m := Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
  simp only [axisOf, pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem length_grid {i : ZeigerInstance} {v : Pos i → ℕ}
    (he : ∀ p, v p = (rayValues i v p).card) {m : ℕ} (hb : rows i * cols i < m) :
    (bitEncode (grid v)).length ≤
      rows i * (2 * (cols i * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1)) + 1) := by
  have hv (p : Pos i) : v p < m := (value_bound he p).trans_lt hb
  have hl (p : Pos i) : (bitEncode (recordOf v p)).length ≤ 2 * m + 1 + m * (2 * m + 1) := by
    have hs : (v p).size ≤ m := Nat.size_le.mpr ((hv p).trans Nat.lt_two_pow_self)
    have ht := bounded_nat_list_encode_length_le (rayValues i v p).sort m
      (by rw [Finset.length_sort, ← he]; exact (hv p).le) (by
        intro a ha
        obtain ⟨q, -, rfl⟩ := mem_rayValues.mp ((Finset.mem_sort _).mp ha)
        exact hv q)
    change (delimit (encodeNat (v p)) ++ bitEncode (rayValues i v p).sort).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  have hr (r : Fin (rows i)) := length_encode_list_le
    (List.ofFn fun c => recordOf v (r, c)) (B := 2 * m + 1 + m * (2 * m + 1)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ha
      exact hl (r, c))
  simp only [List.length_ofFn] at hr
  have ht := length_encode_list_le (grid v)
    (B := cols i * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1)) (by
      intro a ha
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
      exact hr r)
  simpa only [grid, List.length_ofFn] using ht

private theorem length_certificate {x : Bits} {i : ZeigerInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {v : Pos i → ℕ} (he : ∀ p, v p = (rayValues i v p).card) :
    (certificate v).length ≤ 80 * (x.length + 1) ^ 3 := by
  have ht := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
  have hm : i.map List.length = List.replicate (rows i) (cols i) :=
    List.map_eq_replicate_iff.mpr hw.2.2.1
  rw [hm, List.sum_replicate, smul_eq_mul] at ht
  let m := x.length + 1
  have hb : rows i * cols i < m := Nat.lt_succ_of_le ht
  have hr := (Nat.le_mul_of_pos_right (rows i) hw.2.1).trans hb.le
  have hc := (Nat.le_mul_of_pos_left (cols i) hw.1).trans hb.le
  have hg := length_grid he hb
  have hR := length_axis hr
  have hC := length_axis hc
  have hs : (rows i * cols i + 1).size ≤ m := Nat.size_le.mpr
    (Nat.succ_le_of_lt hb |>.trans_lt Nat.lt_two_pow_self)
  have hprod := Nat.mul_le_mul_right (2 * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1)) hb.le
  simp only [certificate, pack, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  change _ ≤ 80 * m ^ 3
  have hm' : 1 ≤ m := Nat.succ_pos _
  have hm₂ : m ≤ m ^ 2 := by nlinarith
  have hm₃ : m ^ 2 ≤ m ^ 3 := by nlinarith
  linarith

/-- **ZEIGER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem zeiger_mem_NP :
    zeigerDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, verifyGrid, polyVerifyGrid, fun x => ?_⟩
  cases hx : bitDecode (α := ZeigerInstance) x with
  | none => simp [zeigerDec, verifyGrid, hx]
  | some i =>
    simp only [zeigerDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, hp, hg, he⟩
      refine ⟨certificate v, ?_, complete hx hw hp hg he⟩
      simpa using length_certificate hx hw (v := v) he
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.Zeiger
