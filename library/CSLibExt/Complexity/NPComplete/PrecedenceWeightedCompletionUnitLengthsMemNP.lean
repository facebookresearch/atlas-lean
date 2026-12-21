/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Perm.Subperm

/-!
# Unit-time weighted completion with precedence belongs to NP

Each certificate row gives a job, the total weight `W` of the suffix starting there and the
cost `S` of running that suffix from time zero. Prepending a unit job of weight `w` changes
`(W, S)` to `(W + w, S + (W + w))`: every old job finishes one unit later. Thus the verifier
only needs binary addition and comparison. Positive weights make `W` strictly decreasing, so
it also witnesses the order of jobs. Both numbers are bounded by the cost of the full schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PrecedenceWeightedCompletion
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le polyNatAdd
  size_decodeNat_le)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Jobs := List (ℕ × ℕ)
private abbrev zeroRow : Row := (0, 0, 0)

private def step (J : Jobs) (e f : Row) : Bool :=
  decide (e.1 < J.length) && decide (f.2.1 + (J.getD e.1 (0, 0)).2 = e.2.1) &&
    decide (f.2.2 + e.2.1 = e.2.2)

-- The empty suffix contributes zero weight and zero cost, including for an empty schedule.
private def linked (J : Jobs) (C : List Row) : Prop :=
  ((C.zip (C ++ [zeroRow]).tail).all fun p => step J p.1 p.2) = true

private theorem linked_cons (J : Jobs) (e : Row) (C : List Row) :
    linked J (e :: C) ↔ step J e (C.headD zeroRow) = true ∧ linked J C := by
  cases C <;> simp [linked]

private theorem exists_linked (J : Jobs) (L : List ℕ) (hb : ∀ j ∈ L, j < J.length) :
    ∃ C : List Row, C.map Prod.fst = L ∧ linked J C := by
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons j L ih =>
    obtain ⟨C, hC, hc⟩ := ih fun k hk => hb k (List.mem_cons_of_mem _ hk)
    let f := C.headD zeroRow
    let w := f.2.1 + (J.getD j (0, 0)).2
    refine ⟨(j, w, f.2.2 + w) :: C, by simp [hC], (linked_cons ..).2 ⟨?_, hc⟩⟩
    simp [step, hb j List.mem_cons_self, w, f]

private theorem linked_spec {J : Jobs} (hj : ∀ j ∈ J, j.1 = 1 ∧ 0 < j.2)
    {C : List Row} (hc : linked J C) :
    (∀ e ∈ C, e.1 < J.length ∧ e.2.1 ≤ (C.headD zeroRow).2.1 ∧
      e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ (C.headD zeroRow).2.2) ∧
    C.Pairwise (fun e f => f.2.1 < e.2.1) ∧
    ∀ t s, ((C.map Prod.fst).foldl (WeightedCompletionStep J) (t, s)).2 =
      s + (C.headD zeroRow).2.1 * t + (C.headD zeroRow).2.2 := by
  induction C with
  | nil => simp [zeroRow]
  | cons e C ih =>
    obtain ⟨hs, hC⟩ := (linked_cons ..).1 hc
    obtain ⟨hb, hp, hf⟩ := ih hC
    simp only [step, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨he, hw⟩, hcost⟩ := hs
    have hm : J.getD e.1 (0, 0) ∈ J := by
      rw [List.getD_eq_getElem _ _ he]
      exact List.getElem_mem he
    obtain ⟨hu, hpos⟩ := hj _ hm
    simp only [List.headD_cons, List.pairwise_cons]
    refine ⟨?_, ⟨?_, hp⟩, ?_⟩
    · intro f h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨he, le_rfl, by omega, le_rfl⟩
      · have := hb f h
        omega
    · intro f h
      have := hb f h
      omega
    · intro t s
      simp only [List.map_cons, List.foldl_cons, WeightedCompletionStep, hu]
      rw [hf, ← hcost, ← hw]
      ring

private theorem rank_iff {C : List Row} (hp : C.Pairwise fun e f => f.2.1 < e.2.1)
    (hn : (C.map Prod.fst).Nodup) {e f : Row} (he : e ∈ C) (hf : f ∈ C) :
    (C.map Prod.fst).idxOf e.1 < (C.map Prod.fst).idxOf f.1 ↔ f.2.1 < e.2.1 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hf
  have idx (k : ℕ) (hk : k < C.length) : (C.map Prod.fst).idxOf C[k].1 = k := by
    have hk' : k < (C.map Prod.fst).length := by simpa using hk
    exact (congrArg (fun j => (C.map Prod.fst).idxOf j)
      (List.getElem_map (l := C) (h := hk') Prod.fst).symm).trans (hn.idxOf_getElem k hk')
  rw [idx a ha, idx b hb]
  refine ⟨List.pairwise_iff_getElem.mp hp a b ha hb, fun h => ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hab
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (List.pairwise_iff_getElem.mp hp b a hb ha hba)).elim

private def Accepts (i : PrecedenceWeightedCompletionInstance) (C : List Row) : Prop :=
  (∀ j ∈ i.1, j.1 = 1 ∧ 0 < j.2) ∧ 0 < i.2.2 ∧ C.length = i.1.length ∧ linked i.1 C ∧
  (∀ e ∈ C, e.2.2 ≤ i.2.2) ∧ (∀ e ∈ C, ∀ f ∈ C, e.1 = f.1 → e.2.1 = f.2.1) ∧
  ∀ p ∈ i.2.1, ∃ e ∈ C, e.1 = p.1 ∧ ∃ f ∈ C, f.1 = p.2 ∧ f.2.1 < e.2.1

private theorem sound {i : PrecedenceWeightedCompletionInstance} {C : List Row}
    (h : Accepts i C) : RestrictedWellFormed i ∧ PrecedenceWeightedCompletionFeasible i := by
  obtain ⟨hj, hK, hl, hc, hbound, hu, hedges⟩ := h
  obtain ⟨hb, hp, hf⟩ := linked_spec hj hc
  have hn : (C.map Prod.fst).Nodup := List.pairwise_map.mpr
    (hp.imp_of_mem fun he hg hlt heq => (hu _ he _ hg heq).symm.not_lt hlt)
  have ho : (C.map Prod.fst).Perm (List.range i.1.length) := by
    refine (hn.subperm ?_).perm_of_length_le (by simp [hl])
    intro j h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (hb _ he).1
  refine ⟨⟨?_, hj, hK⟩, C.map Prod.fst, ho, ?_, ?_⟩
  · intro p h
    obtain ⟨e, he, ha, f, hg, hb', hlt⟩ := hedges p h
    rw [← ha, ← hb']
    exact ⟨(hb _ he).1, (hb _ hg).1, fun heq => (hu _ he _ hg heq).symm.not_lt hlt⟩
  · intro p h
    obtain ⟨e, he, ha, f, hg, hb', hlt⟩ := hedges p h
    rw [← ha, ← hb']
    exact (rank_iff hp hn he hg).mpr hlt
  · rw [WeightedCompletion, hf]
    simp only [Nat.mul_zero, Nat.zero_add]
    cases C with
    | nil => exact Nat.zero_le _
    | cons e C => exact hbound e List.mem_cons_self

private theorem complete {i : PrecedenceWeightedCompletionInstance} (hw : RestrictedWellFormed i)
    (h : PrecedenceWeightedCompletionFeasible i) : ∃ C, Accepts i C := by
  obtain ⟨L, ho, he, hK⟩ := h
  obtain ⟨C, rfl, hc⟩ := exists_linked i.1 L fun j hj => List.mem_range.mp (ho.subset hj)
  obtain ⟨hb, hp, hf⟩ := linked_spec hw.2.1 hc
  have hn := ho.nodup_iff.mpr List.nodup_range
  rw [WeightedCompletion, hf] at hK
  simp only [Nat.mul_zero, Nat.zero_add] at hK
  refine ⟨C, hw.2.1, hw.2.2, by simpa using ho.length_eq, hc, fun e h =>
    (hb e h).2.2.2.trans hK, ?_, ?_⟩
  · intro e h f h' heq
    rw [List.inj_on_of_nodup_map hn h h' heq]
  · intro p h
    obtain ⟨ha, hb', -⟩ := hw.1 p h
    obtain ⟨e, h₁, h₃⟩ := List.mem_map.mp (ho.mem_iff.mpr (List.mem_range.mpr ha))
    obtain ⟨f, h₂, h₄⟩ := List.mem_map.mp (ho.mem_iff.mpr (List.mem_range.mpr hb'))
    refine ⟨e, h₁, h₃, f, h₂, h₄, (rank_iff hp hn h₁ h₂).mp ?_⟩
    rw [h₃, h₄]
    exact he p h

/-! ## Reading the certificate on the original bit strings -/

private abbrev Bits := List Bool

private def weight (e : Bits) := firstFrame (afterFrame e)
private def cost (e : Bits) := afterFrame (afterFrame e)

private theorem fields {b : Bits} {e : Row} (h : bitDecode b = some e) :
    decodeNat (firstFrame b) = e.1 ∧ decodeNat (weight b) = e.2.1 ∧ decodeNat (cost b) = e.2.2 := by
  obtain ⟨j, w, s⟩ := e
  obtain ⟨hj, hr⟩ := decode_pair_fields h
  obtain ⟨hw, hs⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hj, Option.some.inj hw, Option.some.inj hs⟩

private def stepRaw (r e f : Bits) : Bool :=
  frameLt (firstFrame e) r &&
    decide (decodeNat (weight f) + decodeNat (afterFrame (frameAt (firstFrame e) r)) =
      decodeNat (weight e)) &&
    decide (decodeNat (cost f) + decodeNat (weight e) = decodeNat (cost e))

private theorem stepRaw_eq {r a b : Bits} {J : Jobs} {e f : Row}
    (hr : bitDecode r = some J) (ha : bitDecode a = some e) (hb : bitDecode b = some f) :
    stepRaw r a b = step J e f := by
  obtain ⟨hj, hw, hs⟩ := fields ha
  obtain ⟨-, hw', hs'⟩ := fields hb
  simp only [stepRaw, step, frameLt_decode hr, hw, hs, hw', hs', ← hj]
  by_cases h : decodeNat (firstFrame a) < J.length
  · rw [List.getD_eq_getElem _ _ h, Option.some.inj (decode_pair_fields (frameAt_decode hr h)).2]
    rfl
  · simp [h]

-- Shift by one frame after appending the zero boundary value, so both lists have equal length.
private def shift (w : Bits) : Bits := afterFrame (w ++ delimit (bitEncode zeroRow))

private theorem decode_shift {w : Bits} {C : List Row} (hw : bitDecode w = some C) :
    bitDecode (shift w) = some (C ++ [zeroRow]).tail := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hw
  cases hf with
  | nil => rfl
  | @cons b e bs C _ hs =>
    have h : shift ((List.map delimit (b :: bs)).flatten) =
        ((bs ++ [bitEncode zeroRow]).map delimit).flatten := by
      simp [shift, List.append_assoc]
    rw [h, List.cons_append, List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr
      (List.rel_append hs (.cons (bitDecode_bitEncode zeroRow) .nil))

private def uniqueRaw (a b : Bits) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    decide (decodeNat (weight a) = decodeNat (weight b))

private def rightRaw (c b : Bits) : Bool :=
  decide (decodeNat (firstFrame b) = decodeNat (firstFrame c)) &&
    decide (decodeNat (weight b) < decodeNat (afterFrame c))

private def leftRaw (c a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame c))) &&
    anyF rightRaw (delimit (afterFrame (firstFrame c)) ++ weight a) (afterFrame c)

private def edgeRaw (w p : Bits) : Bool := anyF leftRaw (delimit p ++ w) w

private theorem edgeRaw_eq {w q : Bits} {C : List Row} {p : ℕ × ℕ}
    (hw : bitDecode w = some C) (hq : bitDecode q = some p) :
    edgeRaw w q = C.any (fun e => decide (e.1 = p.1) &&
      C.any (fun f => decide (f.1 = p.2) && decide (f.2.1 < e.2.1))) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, hv⟩ := decode_pair_fields hq
  refine anyF_decode hw fun a e ha => ?_
  simp only [leftRaw, firstFrame_delimit, afterFrame_delimit, (fields ha).1, Option.some.inj hu]
  congr 1
  refine anyF_decode hw fun b f hb => ?_
  simp only [rightRaw, firstFrame_delimit, afterFrame_delimit, (fields hb).1, (fields hb).2.1,
    (fields ha).2.1, Option.some.inj hv]

-- On the instance triple the same projections read the precedence list and the bound.
private def checkRaw (x w : Bits) : Bool :=
  allF (fun _ j => decide (decodeNat (firstFrame j) = decodeNat (encodeNat 1)) &&
    decide (decodeNat [] < decodeNat (afterFrame j))) [] (firstFrame x) &&
  decide (decodeNat [] < decodeNat (cost x)) &&
  all2 (fun _ _ _ => true) [] w (firstFrame x) &&
  all2 stepRaw (firstFrame x) w (shift w) &&
  allF (fun k a => !decide (decodeNat k < decodeNat (cost a))) (cost x) w &&
  allF (fun r a => allF uniqueRaw a r) w w &&
  allF edgeRaw w (weight x)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PrecedenceWeightedCompletionInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && checkRaw q.1 q.2

private theorem checkRaw_iff {x w : Bits} {i : PrecedenceWeightedCompletionInstance} {C : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = true ↔ Accepts i C := by
  obtain ⟨J, P, K⟩ := i
  obtain ⟨hj, hr⟩ := decode_pair_fields hx
  obtain ⟨hp, hk⟩ := decode_pair_fields hr
  have hK : decodeNat (cost x) = K := Option.some.inj hk
  have hP : bitDecode (weight x) = some P := hp
  have hl : (C ++ [zeroRow]).tail.length = C.length := by simp
  unfold checkRaw
  rw [allF_decode hj (Q := fun j => decide (j.1 = 1) && decide (0 < j.2)) (by
        rintro b ⟨p, v⟩ h
        obtain ⟨h₁, h₂⟩ := decode_pair_fields h
        simp only [Option.some.inj h₁, Option.some.inj h₂, decode_encodeNat]; rfl),
      hK, all2_decode hw hj (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
      all2_decode hw (decode_shift hw) (fun _ _ _ _ ha hb => stepRaw_eq hj ha hb), hl,
      allF_decode hw (Q := fun e => !decide (K < e.2.2))
        (fun _ _ ha => by rw [hK, (fields ha).2.2]),
      allF_decode hw (P := fun r a => allF uniqueRaw a r) (c := w)
        (Q := fun e => C.all fun f => !decide (e.1 = f.1) || decide (e.2.1 = f.2.1))
        (fun _ _ ha => allF_decode hw fun _ _ hb => by
          simp only [uniqueRaw, (fields ha).1, (fields ha).2.1, (fields hb).1, (fields hb).2.1]),
      allF_decode hP (fun _ _ h => edgeRaw_eq hw h)]
  simp only [Accepts, linked, show decodeNat [] = 0 from rfl, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Bool.or_eq_true, ← imp_iff_not_or, implies_true, and_true, true_and, and_assoc]

/-! ## Polynomial time and certificate size -/

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have M : IsPolyTime weight := A.comp F
  have D : IsPolyTime cost := A.comp A
  have z := polyConst []
  have jobs := polyAllF (P := fun _ j => decide (decodeNat (firstFrame j) =
      decodeNat (encodeNat 1)) && decide (decodeNat [] < decodeNat (afterFrame j)))
    (combine Bool.and (polyNatEq (A.comp F) (polyConst (encodeNat 1))) (polyNatLt z D))
    z (hx.comp F)
  have len := polyAll2 (P := fun _ _ _ => true) (z.comp polyIsEmpty) z hw (hx.comp F)
  have hstep : IsPolyTime fun s => stepRaw (firstFrame s) (weight s) (cost s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (M.comp F) F)
      (polyNatAdd (D.comp M) ((polyFrameAt (M.comp F) F).comp A) (M.comp M)))
      (polyNatAdd (D.comp D) (M.comp M) (M.comp D))
  have hshift : IsPolyTime fun s => shift (W s) :=
    (StreamScan.polyAppend hw (polyConst (delimit (bitEncode zeroRow)))).comp A
  have steps := polyAll2 (P := stepRaw) hstep (hx.comp F) hw hshift
  have bound := polyAllF (P := fun k a => !decide (decodeNat k < decodeNat (cost a)))
    (polyNotB (polyNatLt F (A.comp D))) (hx.comp D) hw
  have hu : IsPolyTime fun s => uniqueRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp F) (A.comp F))) (polyNatEq (F.comp M) (A.comp M))
  have uniq := polyAllF (P := fun r a => allF uniqueRaw a r) (polyAllF hu A F) hw hw
  have hr : IsPolyTime fun s => rightRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatLt (A.comp M) (F.comp A))
  have hl : IsPolyTime fun s => leftRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) ((F.comp F).comp F))
      (polyAnyF hr (polyPack ((F.comp F).comp A) (A.comp M)) (F.comp A))
  have hedges := polyAllF (P := edgeRaw) (polyAnyF hl (polyPack A F) F) hw (hx.comp M)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and jobs (polyNatLt z (hx.comp D))) len) steps) bound) uniq) hedges

private theorem polyVerify : IsPolyTime verify := by
  have u : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  have pairs : PolyDecodable Jobs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable PrecedenceWeightedCompletionInstance :=
    polyDecodable_prod pairs (polyDecodable_prod pairs polyDecodable_nat)
  have rows : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (rows _ w))
    (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

private theorem short {x : Bits} {i : PrecedenceWeightedCompletionInstance} {C : List Row}
    (hx : bitDecode x = some i) (h : Accepts i C) :
    (bitEncode C).length ≤ x.length * (10 * x.length + 11) := by
  obtain ⟨J, P, K⟩ := i
  obtain ⟨hj, -, hl, hc, hbound, -⟩ := h
  have hn := decoded_fst_list_length_le hx
  have hb := (linked_spec hj hc).1
  have hk : decodeNat (afterFrame (afterFrame x)) = K :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  have hK : K.size ≤ x.length + 1 := by
    rw [← hk]
    exact (size_decodeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  have hrow (e : Row) (he : e ∈ C) : (bitEncode e).length ≤ 5 * x.length + 5 := by
    have hj' : e.1.size ≤ x.length := Nat.size_le.mpr
      (((hb e he).1.trans_le hn).trans Nat.lt_two_pow_self)
    have hs := (Nat.size_le_size (hbound e he)).trans hK
    have hw := (Nat.size_le_size (hb e he).2.2.1).trans hs
    change (delimit (encodeNat e.1) ++ (delimit (encodeNat e.2.1) ++ encodeNat e.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  exact (length_encode_list_le _ C hrow).trans (Nat.mul_le_mul (hl.le.trans hn) (by omega))

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP when all task lengths are
`1`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceWeightedCompletionUnitLengths_mem_NP :
    precedenceWeightedCompletionUnitLengthsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 11), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceWeightedCompletionInstance) x with
  | none => simp [precedenceWeightedCompletionUnitLengthsDec, hx, verify]
  | some i =>
    simp only [precedenceWeightedCompletionUnitLengthsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hC⟩ := complete hw hf
      refine ⟨bitEncode C, by simpa using short hx hC, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode C)).mpr hC
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some C =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
