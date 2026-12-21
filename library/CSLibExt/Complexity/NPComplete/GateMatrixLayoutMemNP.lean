/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GateMatrixLayoutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Fin.Tuple.Sort

/-!
# GATE MATRIX LAYOUT belongs to NP

In original gate order the certificate gives each gate a rank and a mask of the nets using
that track position. A feasible permutation supplies its positions as ranks. Conversely, ranks
need not be distinct: sorting the gates breaks ties, and every net spanning a gate in sorted
order also spans its rank. Thus the verifier need only compare ranks, not check bijectivity.

Each mask must mark at most `k` rows. For each unmarked row the verifier checks that all its
ones have ranks strictly below the gate's rank or all strictly above. The two alternatives are
parallel scans of the row and certificate, including a length check. The same framed loops
work on noncanonical encodings of the natural numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Gate := ℕ × List Bool
private abbrev Layout := List Gate

/-- The decoded counterpart of a simultaneous scan of two frame sequences. -/
private def together {α β : Type} (P : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  decide (xs.length = ys.length) && (xs.zip ys).all fun z => P z.1 z.2

private theorem together_iff {α β : Type} (dx : α) (dy : β) {P : α → β → Bool}
    {xs : List α} {ys : List β} : together P xs ys = true ↔ xs.length = ys.length ∧
      ∀ j < xs.length, P (xs.getD j dx) (ys.getD j dy) = true := by
  have eq : together P xs ys = true ↔ List.Forall₂ (fun a b => P a b = true) xs ys := by
    simp only [together, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.forall₂_iff_zip, Prod.forall]
  rw [eq, List.forall₂_iff_get]
  refine and_congr_right fun h => ⟨fun f j hj => ?_, fun f j hj hj' => ?_⟩
  · have hj' : j < ys.length := h ▸ hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    exact f j hj hj'
  · simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj', List.get_eq_getElem]
      using f j hj

private def offTrack (c : Layout) (p : ℕ) (row : List Bool) (mark : Bool) : Bool :=
  mark || together (fun bit g => !bit || decide (p < g.1)) row c ||
    together (fun bit g => !bit || decide (g.1 < p)) row c

private def checkLayout (i : GateMatrixLayoutInstance) (c : Layout) : Bool :=
  decide (i.2 ≠ 0) && i.1.all (fun row => decide (row.length = c.length)) &&
    c.all fun g => !decide (i.2 < g.2.count true) && together (offTrack c g.1) i.1 g.2

/-- Sorting converts any passing system of ranks into a gate permutation. -/
private theorem sound {i : GateMatrixLayoutInstance} {c : Layout} (h : checkLayout i c = true) :
    WellFormed i ∧ GateMatrixLayoutFeasible i := by
  simp only [checkLayout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨hk, hw⟩, hm⟩ := h
  have hwf : WellFormed i := by
    refine ⟨?_, by omega⟩
    intro row hr
    have hc : cols i = c.length := by
      unfold cols
      cases he : i.1 with
      | nil => simp [he] at hr
      | cons a l => exact hw a (by simp [he])
    exact (hw row hr).trans hc.symm
  have hlen : cols i ≤ c.length := by
    unfold cols
    cases he : i.1 with
    | nil => simp
    | cons a l => exact (hw a (by simp [he])).le
  let gate := fun a : Fin (cols i) => c.getD a.val (0, [])
  let rank := fun a => (gate a).1
  let τ := Tuple.sort rank
  refine ⟨hwf, τ.symm, fun p => ?_⟩
  have hmem : gate (τ p) ∈ c := by
    have hj := (τ p).isLt.trans_le hlen
    rw [show gate (τ p) = c[(τ p).val] from List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  let mask := (gate (τ p)).2
  obtain ⟨hcount, hrows⟩ := hm _ hmem
  obtain ⟨hl, hrow⟩ := (together_iff [] false).mp hrows
  have he : List.ofFn (fun r : Fin (rows i) => mask.getD r.val false) = mask := by
    apply List.ext_getElem (by simp [rows, mask, hl])
    intro j _ hj
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
  change mask.count true ≤ i.2 at hcount
  rw [← he, List.count_ofFn] at hcount
  refine le_trans (Finset.card_le_card fun r hr => ?_) hcount
  obtain ⟨a, b, ha, hb, hap, hpb⟩ := (Finset.mem_filter.mp hr).2
  have hleft : rank a ≤ rank (τ p) := by
    simpa [Function.comp_apply, τ] using Tuple.monotone_sort rank hap
  have hright : rank (τ p) ≤ rank b := by
    simpa [Function.comp_apply, τ] using Tuple.monotone_sort rank hpb
  have hrlen : (i.1.getD r.val []).length = cols i := by
    rw [List.getD_eq_getElem _ _ (show r.val < i.1.length from r.isLt)]
    exact hwf.1 _ (List.getElem_mem r.isLt)
  have ht := hrow r.val r.isLt
  simp only [offTrack, Bool.or_eq_true, together_iff false ((0, []) : Gate)] at ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases ht with (hmark | h) | h
  · exact hmark
  · have hh := h.2 a.val (hrlen.symm ▸ a.isLt)
    unfold entry at ha
    simp only [ha, Bool.not_true, Bool.false_eq_true, false_or, decide_eq_true_eq] at hh
    exact (not_lt_of_ge hleft hh).elim
  · have hh := h.2 b.val (hrlen.symm ▸ b.isLt)
    unfold entry at hb
    simp only [hb, Bool.not_true, Bool.false_eq_true, false_or, decide_eq_true_eq] at hh
    exact (not_lt_of_ge hright hh).elim

/-- The gate ranks are their new positions, with precisely the nets covering each position. -/
private def layoutOf (i : GateMatrixLayoutInstance) (σ : Equiv.Perm (Fin (cols i))) : Layout :=
  List.ofFn fun a => ((σ a).val, List.ofFn fun r => decide (Covers i σ r (σ a)))

private theorem complete {i : GateMatrixLayoutInstance} (hw : WellFormed i)
    {σ : Equiv.Perm (Fin (cols i))}
    (hs : ∀ p, (Finset.univ.filter fun r => Covers i σ r p).card ≤ i.2) :
    checkLayout i (layoutOf i σ) = true := by
  have hc : (layoutOf i σ).length = cols i := List.length_ofFn
  simp only [checkLayout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hc,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine ⟨⟨Nat.ne_of_gt hw.2, hw.1⟩, fun g hg => ?_⟩
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
  constructor
  · simpa only [List.count_ofFn, decide_eq_true_eq] using
      (show (Finset.univ.filter fun r => Covers i σ r (σ a)).card ≤ i.2 from hs _)
  rw [together_iff [] false]
  refine ⟨by simp [rows], fun j hj => ?_⟩
  let r : Fin (rows i) := ⟨j, hj⟩
  have hr : (i.1.getD j []).length = cols i := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hw.1 _ (List.getElem_mem hj)
  have hmark : (List.ofFn fun s => decide (Covers i σ s (σ a))).getD j false =
      decide (Covers i σ r (σ a)) := by
    simp [List.getD_eq_getElem?_getD, show j < rows i from hj, r]
  have hgate (t : ℕ) (ht : t < cols i) : ((layoutOf i σ).getD t (0, [])).1 =
      (σ ⟨t, ht⟩).val := by simp [layoutOf, List.getD_eq_getElem?_getD, ht]
  simp only [offTrack, Bool.or_eq_true, together_iff false ((0, []) : Gate), hr, hc,
    true_and, hmark, decide_eq_true_eq, Bool.not_eq_true']
  by_cases hl : ∃ b, entry i r b.val = true ∧ σ b ≤ σ a
  · obtain ⟨b, hb, hba⟩ := hl
    by_cases hu : ∃ d, entry i r d.val = true ∧ σ a ≤ σ d
    · obtain ⟨d, hd, had⟩ := hu
      exact Or.inl (Or.inl ⟨b, d, hb, hd, hba, had⟩)
    right
    intro t ht
    have hlt : entry i r t = true → (σ ⟨t, ht⟩).val < (σ a).val :=
      fun he => lt_of_not_ge fun h => hu ⟨⟨t, ht⟩, he, h⟩
    rw [hgate t ht]
    exact or_iff_not_imp_left.mpr fun he => hlt (Bool.eq_true_of_not_eq_false he)
  left; right
  intro t ht
  have hlt : entry i r t = true → (σ a).val < (σ ⟨t, ht⟩).val :=
    fun he => lt_of_not_ge fun h => hl ⟨⟨t, ht⟩, he, h⟩
  rw [hgate t ht]
  exact or_iff_not_imp_left.mpr fun he => hlt (Bool.eq_true_of_not_eq_false he)

/-! ### Scans of the encoded matrix and layout -/

private abbrev Bits := List Bool

/-- Keep one Boolean frame for each occupied track. -/
private def occupied : Bits → Bits :=
  blocks [] (fun _ => []) (fun last => if last = some true then delimit [true] else [])

private theorem occupied_decode {y m : Bits} (hy : bitDecode y = some m) :
    occupied y = bitEncode (m.filter fun b => b == true) := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some m at hy
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hps]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hy hps hm
  induction hf with
  | nil => simp [occupied]; rfl
  | @cons p b ps bs hp _ ih =>
    unfold occupied at ih ⊢
    rw [bool_eq_of_decode hp, List.map_cons, List.flatten_cons, blocks_frame, ih]
    cases b <;> rfl

private def above (p bit g : Bits) : Bool :=
  !bit.headD false || decide (decodeNat p < decodeNat (firstFrame g))

private def below (p bit g : Bits) : Bool :=
  !bit.headD false || decide (decodeNat (firstFrame g) < decodeNat p)

private def rowTest (pc row mark : Bits) : Bool :=
  mark.headD false || all2 above (firstFrame pc) row (afterFrame pc) ||
    all2 below (firstFrame pc) row (afterFrame pc)

private def gateTest (xc g : Bits) : Bool :=
  !frameLt (afterFrame (firstFrame xc)) (occupied (afterFrame g)) &&
    all2 rowTest (delimit (firstFrame g) ++ afterFrame xc) (firstFrame (firstFrame xc))
      (afterFrame g)

private def widthTest (c row : Bits) : Bool := all2 (fun _ _ _ => true) c row c

private def scanLayout (x w : Bits) : Bool :=
  !decide (decodeNat (afterFrame x) = decodeNat []) && allF widthTest w (firstFrame x) &&
    allF gateTest (delimit x ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GateMatrixLayoutInstance) q.1).isSome &&
    (bitDecode (α := Layout) q.2).isSome && scanLayout q.1 q.2

private theorem rowTest_eq {w y z : Bits} {c : Layout} {row : Bits} {mark : Bool}
    (hw : bitDecode w = some c) (hy : bitDecode y = some row) (hz : bitDecode z = some mark)
    (p : Bits) : rowTest (delimit p ++ w) y z = offTrack c (decodeNat p) row mark := by
  simp only [rowTest, offTrack, firstFrame_delimit, afterFrame_delimit, bool_eq_of_decode hz,
    List.headD_cons, together]
  rw [all2_decode hy hw (P := above) (Q := fun bit g => !bit || decide (decodeNat p < g.1)),
    all2_decode hy hw (P := below) (Q := fun bit g => !bit || decide (g.1 < decodeNat p))]
  all_goals
    rintro b g bit ⟨n, m⟩ hb hg
    have hn : decodeNat (firstFrame g) = n := Option.some.inj (decode_pair_fields hg).1
    simp [above, below, bool_eq_of_decode hb, hn]

private theorem gateTest_eq {x w g : Bits} {i : GateMatrixLayoutInstance} {c : Layout}
    {e : Gate} (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    (hg : bitDecode g = some e) : gateTest (delimit x ++ w) g =
      (!decide (i.2 < e.2.count true) && together (offTrack c e.1) i.1 e.2) := by
  obtain ⟨M, k⟩ := i
  obtain ⟨n, m⟩ := e
  obtain ⟨hM, hk⟩ := decode_pair_fields hx
  obtain ⟨hn, hm⟩ := decode_pair_fields hg
  simp only [gateTest, firstFrame_delimit, afterFrame_delimit, occupied_decode hm,
    frameLt_decode (bitDecode_bitEncode _), ← List.count_eq_length_filter, together]
  rw [all2_decode hM hm (fun _ _ _ _ hy hz => rowTest_eq hw hy hz (firstFrame g)),
    (Option.some.inj hk : decodeNat (afterFrame x) = k),
    (Option.some.inj hn : decodeNat (firstFrame g) = n)]

private theorem scanLayout_eq {x w : Bits} {i : GateMatrixLayoutInstance} {c : Layout}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : scanLayout x w = checkLayout i c := by
  obtain ⟨M, k⟩ := i
  obtain ⟨hM, hk⟩ := decode_pair_fields hx
  have hwidth (y row : Bits) (hy : bitDecode y = some row) :
      widthTest w y = decide (row.length = c.length) := by
    rw [widthTest, all2_decode hy hw (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl]
    simp
  simp only [scanLayout, checkLayout]
  rw [allF_decode hM hwidth, allF_decode hw (fun _ _ hg => gateTest_eq hx hw hg),
    (Option.some.inj hk : decodeNat (afterFrame x) = k), show decodeNat [] = 0 from rfl,
    ← decide_not]

/-! ### Length of a permutation certificate -/

private theorem layout_length {x : Bits} {i : GateMatrixLayoutInstance}
    (hx : bitDecode x = some i) (σ : Equiv.Perm (Fin (cols i))) :
    (bitEncode (layoutOf i σ)).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨M, k⟩ := i
  have hr : rows (M, k) ≤ x.length := decoded_fst_list_length_le hx
  have hc : cols (M, k) ≤ x.length := by
    obtain ⟨y, z, rfl, hy, -⟩ := decoded_pair_parts hx
    have hl := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hy
    simp only [List.length_append, length_delimit]
    cases M <;> simp [cols] at hl ⊢
    omega
  apply le_trans (MinimumEquivalentDigraph.length_encode_list_le _ (5 * x.length + 1) ?_)
  · rw [layoutOf, List.length_ofFn]
    nlinarith
  intro g hg
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
  have hn : (σ a).val.size ≤ x.length := Nat.size_le.mpr
    (((σ a).isLt.trans_le hc).trans Nat.lt_two_pow_self)
  change (delimit (bitEncode (σ a).val) ++
    bitEncode (List.ofFn fun r => decide (Covers (M, k) σ r (σ a)))).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    length_bitEncode_bits, List.length_ofFn]
  omega

/-! ### Polynomial time and membership -/

private theorem scan_poly {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => scanLayout (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hbit := polyNotB (polyHead (a.comp f))
  have hpos := (a.comp a).comp f
  have hup : IsPolyTime fun s => above (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or hbit (polyNatLt f hpos)
  have hdown : IsPolyTime fun s => below (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or hbit (polyNatLt hpos f)
  have hr : IsPolyTime fun s => rowTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyHead (a.comp a))
      (polyAll2 hup (f.comp f) (a.comp f) (f.comp a)))
      (polyAll2 hdown (f.comp f) (a.comp f) (f.comp a))
  have ho : IsPolyTime occupied := polyBlocks _ _ _
  have hg : IsPolyTime fun s => gateTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt ((f.comp f).comp a) ((a.comp a).comp ho)))
      (polyAll2 hr (polyPack (a.comp f) (f.comp a)) ((f.comp f).comp f) (a.comp a))
  have hwidth : IsPolyTime fun s => widthTest (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true) f a f
  have hzero := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  exact combine Bool.and (combine Bool.and (polyNotB (polyNatEq (hx.comp a) hzero))
    (polyAllF hwidth hw (hx.comp f))) (polyAllF hg (polyPack hx hw) hw)

private theorem verify_poly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hm := polyDecodable_list polyDecodable_bool
  have hi : PolyDecodable GateMatrixLayoutInstance :=
    polyDecodable_prod (polyDecodable_list hm) polyDecodable_nat
  have hc : PolyDecodable Layout := polyDecodable_list (polyDecodable_prod polyDecodable_nat hm)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (scan_poly hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **GATE MATRIX LAYOUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem gateMatrixLayout_mem_NP :
    gateMatrixLayoutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := GateMatrixLayoutInstance) x with
  | none => simp [gateMatrixLayoutDec, hx, verify]
  | some i =>
    simp only [gateMatrixLayoutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs⟩
      refine ⟨bitEncode (layoutOf i σ), by simpa using layout_length hx σ, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        scanLayout_eq hx (bitDecode_bitEncode _)]
      exact complete hw hs
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Layout) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, scanLayout_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout
