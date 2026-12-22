/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularArcColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Circular-arc coloring belongs to NP

The certificate has one frame per arc. A frame carries a color after a self-delimiting tag.
The verifier checks that the full frames are distinct, so two nested scans can distinguish a
position from every other position, even for repeated arcs. For a proper coloring the position
itself serves as the tag. Only the distinctness of the frames matters, not the tag format.

When two arcs intersect, one contains the starting point of the other. The scans therefore
compare binary endpoints in both orders without enumerating the points on the circle.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair)

private theorem start_of_intersection {a b : ℕ × ℕ} {p : ℕ} (ha : OnArc a p) (hb : OnArc b p) :
    OnArc a b.1 ∨ OnArc b a.1 := by
  unfold OnArc at *
  split_ifs at * <;> omega

private def contains (a b p : ℕ) : Bool :=
  if decide (b < a) then !decide (p < a) || !decide (b < p)
  else !decide (p < a) && !decide (b < p)

private theorem contains_iff (a : ℕ × ℕ) (p : ℕ) :
    contains a.1 a.2 p = true ↔ OnArc a p := by
  by_cases h : a.2 < a.1
  · simp [contains, OnArc, h, not_le.mpr h]
  · simp [contains, OnArc, h, le_of_not_gt h]

-- Appending a leading one makes this comparison sensitive to every bit of the frame.
private def key (t : List Bool) := decodeNat (t ++ [true])

private theorem key_injective : Function.Injective key := by
  have h (t : List Bool) : encodeNat (key t) = t ++ [true] :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2 (Or.inr (by simp))
  intro s t he
  exact List.append_cancel_right ((h s).symm.trans ((congrArg encodeNat he).trans (h t)))

private def color (t : List Bool) := decodeNat (afterFrame t)

-- The context packs an arc and its certificate frame. Check the start of the other arc.
private def compatible (c b u : List Bool) : Bool :=
  decide (key (afterFrame c) = key u) || !decide (color (afterFrame c) = color u) ||
    !contains (decodeNat (firstFrame (firstFrame c))) (decodeNat (afterFrame (firstFrame c)))
      (decodeNat (firstFrame b))

private def arcs (x : List Bool) := firstFrame (afterFrame x)

-- The context packs the entire input and certificate for the inner loop.
private def row (c a t : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame a) < decodeNat (firstFrame (firstFrame c))) &&
    decide (color t < decodeNat (afterFrame (afterFrame (firstFrame c)))) &&
    all2 compatible (delimit a ++ t) (arcs (firstFrame c)) (afterFrame c)

private def verify (q : List Bool × List Bool) : Bool :=
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := CircularArcColoringInstance) q.1).isSome &&
    decide (0 < decodeNat k) && (frameLt k (arcs q.1) || frameCountEq k (arcs q.1)) &&
    countCheck false q.2 [false, false] && all2 row (delimit q.1 ++ q.2) (arcs q.1) q.2

/-! ### Reading the two scans by position -/

-- The arc encodings need not be canonical. The witness frames are used verbatim.
private theorem indexed_scan {as : List (ℕ × ℕ)} {e w : List Bool}
    {ts : Fin as.length → List Bool} (he : bitDecode e = some as)
    (hw : undelimitBlocks w = some (List.ofFn ts))
    {P : List Bool → List Bool → List Bool → Bool} {c : List Bool} {Q : Fin as.length → Prop}
    (hp : ∀ j : Fin as.length, ∀ a, bitDecode a = some as[j] → (P c a (ts j) = true ↔ Q j)) :
    all2 P c e w = true ↔ ∀ j, Q j := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hl := hf.length_eq
  have hz : (bs.zip (List.ofFn ts)).length = as.length := by simp [hl]
  simp only [all2, hb, hw, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hl,
    true_and, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_ofFn]
  constructor
  · intro h j
    exact (hp j _ (hf.get (i := j.val) (by omega) j.isLt)).mp (h j.val (by omega))
  · intro h i hi
    exact (hp ⟨i, by omega⟩ _ (hf.get (i := i) (by omega) (by omega))).mpr (h _)

private theorem distinct_frames {n : ℕ} {ts : Fin n → List Bool} {w : List Bool}
    (hw : undelimitBlocks w = some (List.ofFn ts)) :
    countCheck false w [false, false] = true ↔ Function.Injective ts := by
  simp only [countCheck, hw, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, ← List.nodup_ofFn, List.nodup_iff_count_eq_one]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have := List.count_pos_iff.mpr ht
  omega

private theorem row_iff {x w a : List Bool} {i : CircularArcColoringInstance}
    {ts : Fin i.2.1.length → List Bool} (hx : bitDecode x = some i)
    (hw : undelimitBlocks w = some (List.ofFn ts)) (j : Fin i.2.1.length)
    (ha : bitDecode a = some i.2.1[j]) :
    row (delimit x ++ w) a (ts j) = true ↔
      (i.2.1[j].1 < i.1 ∧ i.2.1[j].2 < i.1) ∧ color (ts j) < i.2.2 ∧
      ∀ k, ts j = ts k ∨ color (ts j) ≠ color (ts k) ∨ ¬OnArc i.2.1[j] i.2.1[k].1 := by
  obtain ⟨hL, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hK⟩ := decode_pair_fields hr
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  simp only [row, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
    Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hL, Option.some.inj hK, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine indexed_scan he hw fun k b hb => ?_
  have hb₁ := (decode_pair_fields hb).1
  simp only [compatible, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha₁,
    Option.some.inj ha₂, Option.some.inj hb₁, Bool.or_eq_true, decide_eq_true_eq,
    key_injective.eq_iff, Bool.not_eq_true', ← Bool.not_eq_true, contains_iff, or_assoc]
  exact Iff.rfl

private theorem verify_iff {x w : List Bool} {i : CircularArcColoringInstance}
    {ts : Fin i.2.1.length → List Bool} (hx : bitDecode x = some i)
    (hw : undelimitBlocks w = some (List.ofFn ts)) :
    verify (x, w) = true ↔ WellFormed i ∧ Function.Injective ts ∧
      (∀ j, color (ts j) < i.2.2) ∧
      ∀ j k, j ≠ k → OnArc i.2.1[j] i.2.1[k].1 → color (ts j) ≠ color (ts k) := by
  obtain ⟨he, hK⟩ := decode_pair_fields (decode_pair_fields hx).2
  have rows := indexed_scan (P := row) (c := delimit x ++ w) he hw (fun j _ => row_iff hx hw j)
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, Bool.or_eq_true,
    arcs, frameLt_decode he, frameCountEq_decode he, Option.some.inj hK, decide_eq_true_eq,
    distinct_frames hw, rows, WellFormed, List.forall_mem_iff_get]
  constructor
  · rintro ⟨⟨⟨hpos, hle⟩, hinj⟩, hrows⟩
    refine ⟨⟨fun j => (hrows j).1, hpos, hle.elim Nat.le_of_lt (fun h => h.symm.le)⟩,
      hinj, fun j => (hrows j).2.1, ?_⟩
    intro j k hjk hon
    exact (((hrows j).2.2 k).resolve_left (hinj.ne hjk)).resolve_right (not_not.mpr hon)
  · rintro ⟨⟨hb, hpos, hle⟩, hinj, hc, hf⟩
    refine ⟨⟨⟨hpos, hle.lt_or_eq.imp_right Eq.symm⟩, hinj⟩, fun j => ⟨hb j, hc j, fun k => ?_⟩⟩
    by_cases hjk : j = k
    · exact Or.inl (congrArg ts hjk)
    · exact Or.inr (or_iff_not_imp_right.mpr fun h => hf j k hjk (not_not.mp h))

/-! ### Correctness and certificate size -/

private theorem sound {x w : List Bool} {i : CircularArcColoringInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ CircularArcColoringFeasible i := by
  have hs := (Bool.and_eq_true_iff.mp hv).2
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  have hl := length_eq_of_mapM_eq_some _ hm
  obtain ⟨ts, hw⟩ : ∃ ts : Fin i.2.1.length → List Bool,
      undelimitBlocks w = some (List.ofFn ts) := by
    cases hw : undelimitBlocks w with
    | none => simp [all2, hw] at hs
    | some ws =>
      simp only [all2, arcs, hb, hw, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hlen : ws.length = i.2.1.length := hs.1.symm.trans hl.symm
      exact ⟨_, congrArg some ((List.ofFn_get ws).symm.trans (List.ofFn_congr hlen ws.get))⟩
  obtain ⟨hwell, -, hc, hp⟩ := (verify_iff hx hw).mp hv
  refine ⟨hwell, fun j => ⟨color (ts j), hc j⟩, ?_⟩
  rintro j k hjk ⟨p, -, ha, hb⟩ hcol
  have heq : color (ts j) = color (ts k) := congrArg Fin.val hcol
  rcases start_of_intersection ha hb with h | h
  · exact hp j k hjk h heq
  · exact hp k j hjk.symm h heq.symm

private theorem complete {x : List Bool} {i : CircularArcColoringInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CircularArcColoringFeasible i) :
    ∃ w : List Bool, w.length ≤ 6 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨f, hf⟩ := hf
  let entry (j : Fin i.2.1.length) := (j.val, (f j).val)
  let ts := bitEncode ∘ entry
  refine ⟨bitEncode (List.ofFn entry), ?_, ?_⟩
  · have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have h := GraphColoring.Verification.witness_length_le (List.ofFn entry) x.length (by
      intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact ⟨j.isLt.trans_le hn, (f j).isLt.trans_le (hw.2.2.trans hn)⟩)
    rw [List.length_ofFn] at h
    exact h.trans ((Nat.mul_le_mul_right _ hn).trans (by nlinarith))
  · have ht : undelimitBlocks (bitEncode (List.ofFn entry)) = some (List.ofFn ts) := by
      change undelimitBlocks (((List.ofFn entry).map bitEncode).map delimit).flatten = _
      rw [undelimitBlocks_flatten_delimit, List.map_ofFn]
    have hc (j) : color (ts j) = (f j).val := by
      change decodeNat (afterFrame (delimit (encodeNat j.val) ++ encodeNat (f j).val)) = _
      rw [afterFrame_delimit, decode_encodeNat]
    refine (verify_iff hx ht).mpr ⟨hw, ?_, fun j => by rw [hc]; exact (f j).isLt, ?_⟩
    · intro j k hjk
      have heq := congrArg (bitDecode (α := ℕ × ℕ)) hjk
      simp only [ts, Function.comp_apply, bitDecode_bitEncode, Option.some.injEq] at heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro j k hjk hon
      rw [hc, hc]
      have hmeet : Meet i j k := by
        refine ⟨i.2.1[k].1, (hw.1 _ (List.getElem_mem _)).1, hon, ?_⟩
        unfold OnArc
        split
        · exact ⟨le_rfl, by assumption⟩
        · exact Or.inl le_rfl
      exact fun heq => hf j k hjk hmeet (Fin.ext heq)

/-! ### Polynomial time on the raw encoding -/

private theorem polyCompatible : IsPolyTime fun s =>
    compatible (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ht := hF.comp hA
  have hu := hA.comp hA
  have ha := (hF.comp hF).comp hF
  have hb := (hF.comp hF).comp hA
  have hp := (hA.comp hF).comp hF
  have hkey := polyNatEq (polyAppend ht (polyConst [true])) (polyAppend hu (polyConst [true]))
  have hcolor := polyNatEq (ht.comp hA) (hu.comp hA)
  have hleft := polyNotB (polyNatLt hp ha)
  have hright := polyNotB (polyNatLt hb hp)
  exact combine Bool.or (combine Bool.or hkey (polyNotB hcolor))
    (polyNotB (polyIteB (polyNatLt hb ha) (combine Bool.or hleft hright)
      (combine Bool.and hleft hright)))

private theorem polyRow : IsPolyTime fun s =>
    row (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hF.comp hF
  have ha := hA.comp hF
  have ht := hA.comp hA
  have hends := combine Bool.and (polyNatLt (ha.comp hF) (hx.comp hF))
    (polyNatLt (ha.comp hA) (hx.comp hF))
  have hcolor := polyNatLt (ht.comp hA) ((hx.comp hA).comp hA)
  have hscan := polyAll2 polyCompatible (polyPack ha ht) ((hx.comp hA).comp hF) (hF.comp hA)
  exact combine Bool.and (combine Bool.and hends hcolor) hscan

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hdec : PolyDecodable CircularArcColoringInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat)
  have hpos := polyNatLt (polyConst []) hk
  have hle := combine Bool.or (polyFrameLt hk he) (polyFrameCountEq hk he)
  have hdistinct := (polyPair hw (polyConst [false, false])).comp (isPolyTime_countCheck false)
  have hrows := polyAll2 polyRow (polyPack hx hw) he hw
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hdec _ hx) hpos) hle) hdistinct) hrows
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, arcs]
  rfl

/-- **GRAPH K-COLORABILITY of circular-arc graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem circularArcColoring_mem_NP :
    circularArcColoringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CircularArcColoringInstance) x with
  | none => simp [circularArcColoringDec, verify, hx]
  | some i =>
    simp only [circularArcColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, hv⟩ := complete hx hw hf
      exact ⟨w, by simpa using hl, hv⟩
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
