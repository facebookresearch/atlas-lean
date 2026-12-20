/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HittingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Nodup

/-!
# HITTING SET belongs to NP

The universe size and the budget are binary. Rather than enumerate the universe, choose one
hit per row and list the distinct choices. The verifier checks row entries for duplicates after
normalizing their binary representations. It compares decoded values when looking for hits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HittingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open FrameLoop FrameMap StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Sparse certificates -/

private def check (i : HittingSetInstance) (t : List ℕ) : Bool :=
  decide (0 < i.2.2) && !decide (i.1 < i.2.2) && !decide (i.2.2 < t.length) &&
    i.2.1.all fun c => decide c.Nodup && c.all (fun a => decide (a < i.1)) &&
      t.any fun a => c.any fun b => decide (a = b)

private theorem check_iff (i : HittingSetInstance) (t : List ℕ) :
    check i t = true ↔ WellFormed i ∧ t.length ≤ i.2.2 ∧ ∀ c ∈ i.2.1, ∃ a ∈ t, a ∈ c := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true]
  grind

private theorem sound {i : HittingSetInstance} {t : List ℕ} (h : check i t = true) :
    WellFormed i ∧ HittingSetFeasible i := by
  obtain ⟨hw, ht, hits⟩ := (check_iff i t).mp h
  -- Repetitions and numbers outside the universe can simply be discarded.
  let s := Finset.univ.filter fun a : Fin i.1 => a.val ∈ t
  refine ⟨hw, s, ?_, fun c hc => ?_⟩
  · have hsub : s.image Fin.val ⊆ t.toFinset := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
    rw [← Finset.card_image_of_injective s Fin.val_injective]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans ht)
  · obtain ⟨a, ha, hac⟩ := hits c hc
    exact ⟨⟨a, (hw.1 c hc).2 a hac⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hac⟩

private theorem sparse {i : HittingSetInstance} (hw : WellFormed i) (hf : HittingSetFeasible i) :
    ∃ t : List ℕ, check i t = true ∧ t.length ≤ i.2.1.length ∧ ∀ a ∈ t, a < i.1 := by
  classical
  obtain ⟨s, hs, hit⟩ := hf
  let rows := i.2.1.toFinset
  have pick (c : ↥rows) := hit c.val (List.mem_toFinset.mp c.property)
  let f (c : ↥rows) := (pick c).choose
  let u := rows.attach.image f
  have sub : u ⊆ s := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact (pick c).choose_spec.1
  refine ⟨u.toList.map Fin.val, (check_iff _ _).mpr ⟨hw, ?_, ?_⟩, ?_, ?_⟩
  · simpa using (Finset.card_le_card sub).trans hs
  · intro c hc
    let r : ↥rows := ⟨c, List.mem_toFinset.mpr hc⟩
    have hr : f r ∈ u := Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
    exact ⟨(f r).val, List.mem_map_of_mem (Finset.mem_toList.mpr hr), (pick r).choose_spec.2⟩
  · rw [List.length_map, Finset.length_toList]
    exact Finset.card_image_le.trans (by rw [Finset.card_attach]; exact List.toFinset_card_le _)
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.isLt

private theorem short {x : List Bool} {i : HittingSetInstance} (hx : bitDecode x = some i)
    {t : List ℕ} (hl : t.length ≤ i.2.1.length) (hb : ∀ a ∈ t, a < i.1) :
    (bitEncode t).length ≤ x.length * (2 * x.length + 3) := by
  obtain ⟨n, cs, k⟩ := i
  have ht := hl.trans (decoded_middle_list_length_le hx)
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts hx
    have e : decodeNat p = n := Option.some.inj hp
    rw [← e, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    have := length_normalizeNat_le p
    simp only [List.length_append, length_delimit]
    omega
  exact (list_nat_encode_length_le t n.size fun a ha => Nat.size_le_size (hb a ha).le).trans
    (Nat.mul_le_mul ht (by omega))

/-! ### Checking raw rows -/

-- Remember just the last bit, using `true` for the empty payload, so that a missing high bit
-- is restored exactly for nonempty payloads ending in `false`.
private def distinctRow (r : List Bool) : Bool :=
  FrameCount.countCheck false
    (frameMap (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true r) [true, true]

private theorem distinctRow_eq {r : List Bool} {c : List ℕ} (hr : bitDecode r = some c) :
    distinctRow r = decide c.Nodup := by
  have norm (p : List Bool) :
      scan (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true p = normalizeNat p := by
    cases p with
    | nil => rfl
    | cons b p =>
      unfold normalizeNat
      induction p generalizing b with
      | nil => cases b <;> rfl
      | cons a p ih =>
        specialize ih a
        simp only [scan, List.singleton_append, List.getLast?_cons_cons] at ih ⊢
        rw [ih]
        split <;> rfl
  have canon : frameMap (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true r =
      bitEncode c := by
    rw [decode_list_nat] at hr
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [blocks_decode_sound hp, frameMap_frames, encode_decoded_nat_blocks]
    simp only [norm]
  rw [distinctRow, canon]
  change FrameCount.countCheck false ((c.map bitEncode).map delimit).flatten _ = _
  have inj : Function.Injective (bitEncode (α := ℕ)) :=
    Function.LeftInverse.injective (g := decodeNat) fun a => decode_encodeNat a
  rw [Bool.eq_iff_iff]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit,
    List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq,
    List.length_cons, List.length_nil, not_le]
  rw [← List.nodup_map_iff inj, List.nodup_iff_count_eq_one]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have := List.count_pos_iff.mpr ha
  omega

private def row (ctx r : List Bool) : Bool :=
  distinctRow r && allF (fun n b => decide (decodeNat b < decodeNat n)) (firstFrame ctx) r &&
    anyF (fun u a => anyF (fun v b => decide (decodeNat v = decodeNat b)) a u) r (afterFrame ctx)

private theorem row_eq {n r w : List Bool} {c t : List ℕ}
    (hr : bitDecode r = some c) (hw : bitDecode w = some t) :
    row (delimit n ++ w) r = (decide c.Nodup && c.all (fun a => decide (a < decodeNat n)) &&
      t.any fun a => c.any fun b => decide (a = b)) := by
  rw [row, firstFrame_delimit, afterFrame_delimit, distinctRow_eq hr]
  congr 1
  · congr 1
    exact allF_decode hr fun b a h => by rw [Option.some.inj h]
  · refine anyF_decode hw fun a u ha => anyF_decode hr fun b v hb => ?_
    rw [Option.some.inj ha, Option.some.inj hb]

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let n := firstFrame x
  let k := afterFrame (afterFrame x)
  (bitDecode (α := HittingSetInstance) x).isSome && (bitDecode (α := List ℕ) w).isSome &&
    (!k.isEmpty && !decide (decodeNat n < decodeNat k) && !frameLt k w &&
      allF row (delimit n ++ w) (firstFrame (afterFrame x)))

private theorem verify_eq {x w : List Bool} {i : HittingSetInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some t) : verify (x, w) = check i t := by
  obtain ⟨n, cs, k⟩ := i
  obtain ⟨hn, hp⟩ := decode_pair_fields hx
  obtain ⟨hc, hk⟩ := decode_pair_fields hp
  have pos (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    cases p <;> simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, pos, frameLt_decode hw,
    Option.some.inj hn, Option.some.inj hk, check]
  congr 1
  refine allF_decode hc fun r c hr => ?_
  rw [row_eq hr hw, Option.some.inj hn]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hd : IsPolyTime fun s => distinctRow (afterFrame s) :=
    (polyPair (a.comp (polyFrameMap (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true))
      (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have bounds := polyAllF (P := fun n b => decide (decodeNat b < decodeNat n))
    (polyNatLt a f) (f.comp f) a
  have hit := polyAnyF (P := fun u a => anyF (fun v b => decide (decodeNat v = decodeNat b)) a u)
    (polyAnyF (P := fun v b => decide (decodeNat v = decodeNat b)) (polyNatEq f a) a f) a (f.comp a)
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and hd bounds) hit
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp un
  have w := a.comp un
  have n := x.comp f
  have k := (x.comp a).comp a
  have lists := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable HittingSetInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list lists) polyDecodable_nat)
  have valid := combine Bool.and (inst _ x) (lists _ w)
  have budget := combine Bool.and (combine Bool.and (polyNotB (k.comp polyIsEmpty))
    (polyNotB (polyNatLt n k))) (polyNotB (polyFrameLt k w))
  have rows := polyAllF hr (polyPack n w) ((x.comp a).comp f)
  refine polyFromRaw (combine Bool.and valid (combine Bool.and budget rows)) fun ⟨p, t⟩ => ?_
  have pair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **HITTING SET belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem hittingSet_mem_NP :
    hittingSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := HittingSetInstance) x with
  | none => simp [hittingSetDec, hx, verify]
  | some i =>
    simp only [hittingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, ht, hl, hb⟩ := sparse hw hf
      refine ⟨bitEncode t, by simpa using short hx hl hb, ?_⟩
      exact (verify_eq hx (bitDecode_bitEncode t)).trans ht
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.HittingSet
