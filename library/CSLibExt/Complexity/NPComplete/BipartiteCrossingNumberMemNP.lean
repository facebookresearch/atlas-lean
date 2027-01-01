/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# BIPARTITE CROSSING NUMBER belongs to NP

The certificate is just the two orders. Permuting a list preserves the total length of its
encoded entries, so a linear certificate bound suffices even for binary vertex names.

The raw verifier uses the decoding checks of `OneSidedCrossingMinimizationMemNP`, but a cover
by edge values would lose multiplicities here. Instead, tabulate over the frames of each list:
a vertex lookup emits the index at its unique matching frame, and a double loop over the edges
emits one bit per crossing. Compare the length of this word with the binary budget, without
iterating up to the budget. The binary length conversion follows `ShortSynchronizingWord`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open OneSidedCrossingMinimization (crossings)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)

private abbrev Bits := List Bool
private abbrev Orders := List ℕ × List ℕ

/-! ### Indexed traversal of a framed list -/

-- The body takes the binary position and the raw payload at that position.
private def emit (l : Bits) (body : Bits → Bits → Bits) : Bits :=
  (List.range (frameMarks l).length).flatMap fun j =>
    body (encodeNat j) (frameAt (encodeNat j) l)

private theorem emit_decode {α : Type} [enc : BitstringEncoding α] {l : Bits} {L : List α}
    (hl : bitDecode l = some L) {body : Bits → Bits → Bits} {g : α → Bits}
    (h : ∀ j (hj : j < L.length) b, bitDecode b = some L[j] → body (encodeNat j) b = g L[j]) :
    emit l body = L.flatMap g := by
  have len : (frameMarks l).length = L.length := by
    change (undelimitBlocks l).bind (List.mapM bitDecode) = some L at hl
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
    rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  rw [emit, len, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.length_map] at hj
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  apply h j hj
  simpa only [decode_encodeNat] using
    frameAt_decode hl (j := encodeNat j) (by simpa only [decode_encodeNat] using hj)

private theorem polyBinaryLength : IsPolyTime fun x : Bits => encodeNat x.length := by
  have h (p : Bits) : firstFrame (delimit p) = p := by
    simpa only [List.append_nil] using firstFrame_delimit p []
  simpa only [Function.comp_def, h] using CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame

private theorem polyEmit {l : Bits → Bits} {f : Bits → Bits → Bits → Bits} (hl : IsPolyTime l)
    (hf : ∀ {s i b : Bits → Bits}, IsPolyTime s → IsPolyTime i → IsPolyTime b →
      IsPolyTime fun x => f (s x) (i x) (b x)) : IsPolyTime fun x => emit (l x) (f x) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hi := polyFirstFrame.comp polyBinaryLength
  have ht := polyTabulate (hl.comp hm) hid
    (f := fun j x => f x (encodeNat j.length) (frameAt (encodeNat j.length) (l x)))
    (hf polyAfterFrame hi (polyFrameAt hi (polyAfterFrame.comp hl)))
  simpa only [Function.comp_apply, List.length_replicate, emit] using ht

-- Lookup and counting both emit a fixed word once for each matching entry.
private theorem copies {α : Type} (L : List α) (p : α → Bool) (w : Bits) :
    (L.flatMap fun a => if p a then w else []) = (List.replicate (L.countP p) w).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h, ih, List.replicate_succ]

private def position (l a : Bits) : Bits :=
  emit l fun i b => if decide (decodeNat b = decodeNat a) then i else []

private theorem position_eq {l a : Bits} {L : List ℕ} (hl : bitDecode l = some L)
    (hn : L.Nodup) (ha : decodeNat a ∈ L) : decodeNat (position l a) = L.idxOf (decodeNat a) := by
  rw [position, emit_decode hl (g := fun v =>
    if v == decodeNat a then encodeNat (L.idxOf (decodeNat a)) else [])]
  · rw [copies L (fun v => v == decodeNat a), ← List.count_eq_countP,
      List.count_eq_one_of_mem hn ha]
    simp
  · intro j hj b hb
    rw [show decodeNat b = L[j] from Option.some.inj hb]
    by_cases h : L[j] = decodeNat a
    · simp [← h, hn.idxOf_getElem j hj]
    · simp [h]

private theorem polyPosition {l a : Bits → Bits} (hl : IsPolyTime l) (ha : IsPolyTime a) :
    IsPolyTime fun s => position (l s) (a s) := by
  apply polyEmit (f := fun s i b => if decide (decodeNat b = decodeNat (a s)) then i else []) hl
  intro s i b hs hi hb
  exact polyIte (polyNatEq hb (hs.comp ha)) hi (polyConst [])

/-! ### Counting with multiplicity -/

private def mark (u v e f : Bits) : Bits :=
  if decide (decodeNat (position u (firstFrame e)) < decodeNat (position u (firstFrame f))) &&
      decide (decodeNat (position v (afterFrame f)) < decodeNat (position v (afterFrame e)))
  then [true] else []

private def tally (u v es : Bits) : Bits :=
  emit es fun _ e => emit es fun _ f => mark u v e f

private theorem tally_length {u v es : Bits} {U V : List ℕ} {E : List (ℕ × ℕ)}
    (hu : bitDecode u = some U) (hv : bitDecode v = some V) (he : bitDecode es = some E)
    (nu : U.Nodup) (nv : V.Nodup) (ends : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ V) :
    (tally u v es).length = crossings U V E := by
  let p (q : (ℕ × ℕ) × (ℕ × ℕ)) :=
    decide (U.idxOf q.1.1 < U.idxOf q.2.1 ∧ V.idxOf q.2.2 < V.idxOf q.1.2)
  suffices ht : tally u v es = (E.product E).flatMap (fun q => if p q then [true] else []) by
    rw [ht, copies, List.flatten_replicate_singleton, List.length_replicate]
    rfl
  simp only [tally, List.product, List.flatMap_assoc, List.flatMap_map]
  apply emit_decode he
  intro i hi e he'
  apply emit_decode he
  intro j hj f hf'
  obtain ⟨ei, ej⟩ := decode_pair_fields he'
  obtain ⟨fi, fj⟩ := decode_pair_fields hf'
  have a := ends _ (List.getElem_mem hi)
  have b := ends _ (List.getElem_mem hj)
  have eu : decodeNat (firstFrame e) = E[i].1 := Option.some.inj ei
  have ev : decodeNat (afterFrame e) = E[i].2 := Option.some.inj ej
  have fu : decodeNat (firstFrame f) = E[j].1 := Option.some.inj fi
  have fv : decodeNat (afterFrame f) = E[j].2 := Option.some.inj fj
  rw [mark, position_eq hu nu (eu.symm ▸ a.1), position_eq hu nu (fu.symm ▸ b.1),
    position_eq hv nv (fv.symm ▸ b.2), position_eq hv nv (ev.symm ▸ a.2)]
  simp only [p, eu, ev, fu, fv, Bool.decide_and]

private theorem polyTally {u v es : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (he : IsPolyTime es) : IsPolyTime fun s => tally (u s) (v s) (es s) := by
  refine polyEmit (f := fun s _ e => emit (es s) fun _ f => mark (u s) (v s) e f) he ?_
  intro s _ e hs _ hE
  refine polyEmit (f := fun r _ f => mark (u (s r)) (v (s r)) (e r) f) (hs.comp he) ?_
  intro r _ f hr _ hF
  have hU := (hr.comp hs).comp hu
  have hV := (hr.comp hs).comp hv
  have h := hr.comp hE
  have north := polyNatLt (polyPosition hU (h.comp polyFirstFrame))
    (polyPosition hU (hF.comp polyFirstFrame))
  have south := polyNatLt (polyPosition hV (hF.comp polyAfterFrame))
    (polyPosition hV (h.comp polyAfterFrame))
  exact polyIte (combine Bool.and north south) (polyConst [true]) (polyConst [])

/-! ### Verifying the two orders -/

private def layer (l t : Bits) : Bool :=
  nodupRaw true l && nodupRaw true t && allF natMemRaw l t && allF natMemRaw t l

private theorem layer_iff {l t : Bits} {L T : List ℕ} (hl : bitDecode l = some L)
    (ht : bitDecode t = some T) : layer l t = true ↔ L.Nodup ∧ T.Perm L := by
  rw [layer, nodupRaw_nat hl, nodupRaw_nat ht,
    allF_decode ht (Q := L.contains) (fun _ _ h => by rw [natMemRaw_eq hl, Option.some.inj h]),
    allF_decode hl (Q := T.contains) (fun _ _ h => by rw [natMemRaw_eq ht, Option.some.inj h])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨nl, nt⟩, sub⟩, sup⟩
    exact ⟨nl, (List.perm_ext_iff_of_nodup nt nl).mpr fun a => ⟨sub a, sup a⟩⟩
  · rintro ⟨nl, perm⟩
    exact ⟨⟨⟨nl, perm.symm.nodup nl⟩, fun _ => perm.mem_iff.mp⟩, fun _ => perm.mem_iff.mpr⟩

private theorem polyLayer {l t : Bits → Bits} (hl : IsPolyTime l) (ht : IsPolyTime t) :
    IsPolyTime fun s => layer (l s) (t s) := by
  have mem := polyNatMemRaw polyFirstFrame polyAfterFrame
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNodupRaw true hl) (polyNodupRaw true ht))
    (polyAllF (P := natMemRaw) mem hl ht)) (polyAllF (P := natMemRaw) mem ht hl)

local notation "F" => firstFrame
local notation "A" => afterFrame

private def joins (x e : Bits) : Bool :=
  natMemRaw (F x) (F e) && natMemRaw (F (A x)) (A e)

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let t := q.2
  let es := F (A (A x))
  (bitDecode (α := BipartiteCrossingNumberInstance) x).isSome &&
    (bitDecode (α := Orders) t).isSome &&
    (layer (F x) (F t) && layer (F (A x)) (A t) && allF joins x es) &&
    !decide (decodeNat (A (A (A x))) < (tally (F t) (A t) es).length)

private theorem verify_iff {x t : Bits} {i : BipartiteCrossingNumberInstance} {o : Orders}
    (hx : bitDecode x = some i) (ht : bitDecode t = some o) :
    verify (x, t) = true ↔ (WellFormed i ∧ o.1.Perm i.1 ∧ o.2.Perm i.2.1) ∧
      crossings o.1 o.2 i.2.2.1 ≤ i.2.2.2 := by
  obtain ⟨hl, hr⟩ := decode_pair_fields hx
  obtain ⟨hm, hs⟩ := decode_pair_fields hr
  obtain ⟨he, hk⟩ := decode_pair_fields hs
  obtain ⟨hu, hv⟩ := decode_pair_fields ht
  have ends : allF joins x (F (A (A x))) = true ↔ ∀ e ∈ i.2.2.1, e.1 ∈ i.1 ∧ e.2 ∈ i.2.1 := by
    rw [allF_decode he (Q := fun e => i.1.contains e.1 && i.2.1.contains e.2) fun b e hb => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
      rw [joins, natMemRaw_eq hl, natMemRaw_eq hm, Option.some.inj h₁, Option.some.inj h₂]]
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  have valid : (layer (F x) (F t) && layer (F (A x)) (A t) && allF joins x (F (A (A x)))) = true ↔
      WellFormed i ∧ o.1.Perm i.1 ∧ o.2.Perm i.2.1 := by
    rw [Bool.and_eq_true, Bool.and_eq_true, layer_iff hl hu, layer_iff hm hv, ends, WellFormed]
    tauto
  simp only [verify, hx, ht, Option.isSome_some, Bool.true_and, Option.some.inj hk]
  rw [Bool.and_eq_true, valid, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  apply and_congr_right
  rintro ⟨⟨nl, nm, h⟩, pu, pv⟩
  rw [tally_length hu hv he (pu.symm.nodup nl) (pv.symm.nodup nm) fun e m =>
    ⟨pu.mem_iff.mpr (h e m).1, pv.mem_iff.mpr (h e m).2⟩]

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have t := polyAfterFrame.comp unpack
  have u := t.comp polyFirstFrame
  have v := t.comp polyAfterFrame
  have tail := (x.comp polyAfterFrame).comp polyAfterFrame
  have es := tail.comp polyFirstFrame
  have ns := polyDecodable_list polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input := polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_prod edges
    polyDecodable_nat))
  have parse := combine Bool.and (input _ x) (polyDecodable_prod ns ns _ t)
  have layers := combine Bool.and (polyLayer (x.comp polyFirstFrame) u)
    (polyLayer ((x.comp polyAfterFrame).comp polyFirstFrame) v)
  have edge : IsPolyTime fun s => joins (F s) (A s) :=
    combine Bool.and (polyNatMemRaw (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)) (polyNatMemRaw
        ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))
  have valid := combine Bool.and layers (polyAllF edge x es)
  have budget := polyNotB (polyNatLt (tail.comp polyAfterFrame)
    ((polyTally u v es).comp polyBinaryLength))
  refine polyFromRaw (combine Bool.and (combine Bool.and parse valid) budget) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, decode_encodeNat]

/-! ### Linear certificate bound -/

private theorem orders_length {x : Bits} {i : BipartiteCrossingNumberInstance} {u v : List ℕ}
    (hx : bitDecode x = some i) (pu : u.Perm i.1) (pv : v.Perm i.2.1) :
    (bitEncode (u, v)).length ≤ 3 * x.length + 1 := by
  have len {L T : List ℕ} (p : L.Perm T) : (bitEncode L).length = (bitEncode T).length :=
    ((p.map bitEncode).map delimit).flatten.length_eq
  obtain ⟨hl, hr⟩ := decode_pair_fields hx
  have left := decoded_list_nat_encode_length_le hl
  have right := decoded_list_nat_encode_length_le (decode_pair_fields hr).1
  change (delimit (bitEncode u) ++ bitEncode v).length ≤ _
  rw [List.length_append, length_delimit, len pu, len pv]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 left) 1) right).trans ?_
  have := length_frames x
  have := length_frames (A x)
  omega

/-- **BIPARTITE CROSSING NUMBER belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bipartiteCrossingNumber_mem_NP :
    bipartiteCrossingNumberDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * Polynomial.X + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BipartiteCrossingNumberInstance) x with
  | none => simp [bipartiteCrossingNumberDec, hx, verify]
  | some i =>
    simp only [bipartiteCrossingNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, u, v, pu, pv, hk⟩
      refine ⟨bitEncode (u, v), ?_, (verify_iff hx (bitDecode_bitEncode (u, v))).mpr
        ⟨⟨hw, pu, pv⟩, hk⟩⟩
      simpa using orders_length hx pu pv
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Orders) w with
      | none => simp [verify, hw] at h
      | some o =>
        obtain ⟨⟨hi, pu, pv⟩, hk⟩ := (verify_iff hx hw).mp h
        exact ⟨hi, o.1, o.2, pu, pv, hk⟩

end MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
