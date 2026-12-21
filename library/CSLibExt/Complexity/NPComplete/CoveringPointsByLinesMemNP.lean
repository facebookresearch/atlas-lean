/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Covering points by lines belongs to NP

A certificate lists pairs of points. Distinct endpoints specify the whole line and equal
endpoints certify just that point. Assigning each input point to one covering line leaves
at most as many used lines as input points, even when the binary budget is very large.
Each used line can be represented by two of its input points, with repetition allowed.

The verifier works with integer determinants. Both incidence and duplicate detection use
the values of the signed coordinates, not their possibly nonunique representations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Cert := List (Pt × Pt)
private abbrev Bits := List Bool

private def incident (q a b : ℤ × ℤ) : Bool :=
  decide (q = a) || (!decide (a = b) &&
    decide ((q.1 - a.1) * (b.2 - a.2) = (q.2 - a.2) * (b.1 - a.1)))

private def Covers (i : CoveringPointsByLinesInstance) (c : Cert) : Prop :=
  c.length ≤ i.2 ∧ ∀ q ∈ i.1, ∃ l ∈ c, incident (point q) (point l.1) (point l.2)

private def realPt (a : Pt) : ℝ × ℝ := (point a).map Int.cast Int.cast

private theorem realPt_eq {a b : Pt} : realPt a = realPt b ↔ point a = point b := by
  simp [realPt, Prod.ext_iff]

private theorem on_line {p a b : ℝ × ℝ} (hne : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module', Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · intro h
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := fun h' => hne (Prod.ext (sub_eq_zero.mp hx).symm
        (sub_eq_zero.mp h').symm)
      refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_⟩
      ext <;> simp [AffineMap.lineMap_apply_module', div_mul_cancel₀ _ hy]
      field_simp
      linear_combination -h
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩
      ext <;> simp [AffineMap.lineMap_apply_module', div_mul_cancel₀ _ hx]
      field_simp
      linear_combination h

private theorem incident_iff {q a b : Pt} (hne : point a ≠ point b) :
    incident (point q) (point a) (point b) ↔ realPt q ∈ line[ℝ, realPt a, realPt b] := by
  rw [on_line (mt realPt_eq.mp hne)]
  simp only [incident, hne, decide_false, Bool.not_false, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq, realPt, Prod.map_fst, Prod.map_snd]
  norm_cast
  exact or_iff_right_of_imp fun e => by simp [e]

-- Extend a singleton to a genuine horizontal line. This also supplies a padding line.
private noncomputable def other (a b : Pt) : ℝ × ℝ :=
  if point a = point b then ((realPt a).1 + 1, (realPt a).2) else realPt b

private theorem feasible_of_covers {i : CoveringPointsByLinesInstance} {c : Cert}
    (hc : Covers i c) : CoveringPointsByLinesFeasible i := by
  let pick (j : Fin i.2) := c[j.val]?.getD default
  refine ⟨fun j => (realPt (pick j).1, other (pick j).1 (pick j).2), fun j => ?_, ?_⟩
  · dsimp only
    unfold other
    split
    · simp [Prod.ext_iff]
    · exact mt realPt_eq.mp ‹_›
  · intro q hq
    obtain ⟨⟨a, b⟩, hm, h⟩ := hc.2 q hq
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
    let j : Fin i.2 := ⟨k, hk.trans_le hc.1⟩
    have hp : pick j = (a, b) := by simp [pick, j, List.getElem?_eq_getElem hk, he]
    refine ⟨j, ?_⟩
    change realPt q ∈ line[ℝ, realPt (pick j).1, other (pick j).1 (pick j).2]
    rw [hp]
    by_cases hab : point a = point b
    · have e : point q = point a := by simpa [incident, hab] using h
      rw [realPt_eq.mpr e]
      exact left_mem_affineSpan_pair _ _ _
    · simpa only [other, ite_eq_right hab] using (incident_iff hab).mp h

private theorem short_cover {i : CoveringPointsByLinesInstance} (hk : 0 < i.2)
    (hf : CoveringPointsByLinesFeasible i) :
    ∃ c : Cert, Covers i c ∧ c.length ≤ i.1.length ∧ ∀ l ∈ c, l.1 ∈ i.1 ∧ l.2 ∈ i.1 := by
  classical
  obtain ⟨L, -, hL⟩ := hf
  let : Nonempty (Fin i.2) := ⟨⟨0, hk⟩⟩
  choose! j hj using hL
  change ∀ q ∈ i.1, realPt q ∈ line[ℝ, (L (j q)).1, (L (j q)).2] at hj
  let used := i.1.toFinset.image j
  have rep : ∀ k ∈ used, ∃ l : Pt × Pt, (l.1 ∈ i.1 ∧ l.2 ∈ i.1) ∧
      ∀ q ∈ i.1, j q = k → incident (point q) (point l.1) (point l.2) := by
    intro k h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    replace ha := List.mem_toFinset.mp ha
    by_cases hb : ∃ b ∈ i.1, j b = j a ∧ point a ≠ point b
    · obtain ⟨b, hb, he, hn⟩ := hb
      refine ⟨(a, b), ⟨ha, hb⟩, fun q hq hqa => (incident_iff hn).mpr ?_⟩
      have hbl := hj b hb
      rw [he] at hbl
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (hj a ha) hbl (mt realPt_eq.mp hn), ← hqa]
      exact hj q hq
    · refine ⟨(a, a), ⟨ha, ha⟩, fun q hq hqa => ?_⟩
      have e : point a = point q := by_contra fun hn => hb ⟨q, hq, hqa, hn⟩
      simp [incident, e]
  choose! f hmem hit using rep
  refine ⟨used.toList.map f, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using Finset.card_le_univ used
  · intro q hq
    have hu : j q ∈ used := Finset.mem_image_of_mem j (List.mem_toFinset.mpr hq)
    exact ⟨f (j q), List.mem_map_of_mem (Finset.mem_toList.mpr hu), hit _ hu q hq rfl⟩
  · simpa using (Finset.card_image_le (s := i.1.toFinset) (f := j)).trans
      (List.toFinset_card_le _)
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact hmem k (Finset.mem_toList.mp hk)

/-! ### Arithmetic on signed coordinates -/

-- There is no need to normalize a difference of two naturals. Keep both parts as
-- polynomial-time maps and compare by cross-addition.
private def Signed (z : Bits → ℤ) : Prop :=
  ∃ p n : Bits → Bits, IsPolyTime p ∧ IsPolyTime n ∧
    ∀ s, z s = (decodeNat (p s) : ℤ) - decodeNat (n s)

private theorem Signed.sub {x y : Bits → ℤ} (hx : Signed x) (hy : Signed y) :
    Signed fun s => x s - y s := by
  obtain ⟨p, n, hp, hn, ex⟩ := hx
  obtain ⟨q, m, hq, hm, ey⟩ := hy
  refine ⟨_, _, polyEncodeAdd hp hm, polyEncodeAdd hn hq, fun s => ?_⟩
  simp [ex, ey]
  ring

private theorem Signed.mul {x y : Bits → ℤ} (hx : Signed x) (hy : Signed y) :
    Signed fun s => x s * y s := by
  obtain ⟨p, n, hp, hn, ex⟩ := hx
  obtain ⟨q, m, hq, hm, ey⟩ := hy
  refine ⟨_, _, polyEncodeAdd (polyEncodeMul hp hq) (polyEncodeMul hn hm),
    polyEncodeAdd (polyEncodeMul hp hm) (polyEncodeMul hn hq), fun s => ?_⟩
  simp [ex, ey]
  ring

private theorem Signed.eq {x y : Bits → ℤ} (hx : Signed x) (hy : Signed y) :
    IsPolyTime fun s => decide (x s = y s) := by
  obtain ⟨p, n, hp, hn, e⟩ := hx.sub hy
  dsimp only at e
  convert polyNatEq hp hn using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← sub_eq_zero, e s,
    sub_eq_zero, Int.ofNat_inj]

private def coord (w : Bits) : ℤ := (decodeNat (firstFrame w) : ℤ) - decodeNat (afterFrame w)

private def rawPt (w : Bits) := (coord (firstFrame w), coord (afterFrame w))

private theorem rawPt_decode {w : Bits} {a : Pt} (h : bitDecode w = some a) :
    rawPt w = point a := by
  have hc {x : Bits} {p : ℕ × ℕ} (hx : bitDecode x = some p) : coord x = toInt p := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    change some (decodeNat (firstFrame x)) = some p.1 at h₁
    change some (decodeNat (afterFrame x)) = some p.2 at h₂
    rw [coord, Option.some.inj h₁, Option.some.inj h₂]
    rfl
  exact Prod.ext (hc (decode_pair_fields h).1) (hc (decode_pair_fields h).2)

private theorem signedCoord {f : Bits → Bits} (hf : IsPolyTime f) :
    Signed fun s => coord (f s) :=
  ⟨_, _, hf.comp polyFirstFrame, hf.comp polyAfterFrame, fun _ => rfl⟩

private theorem polyPointEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (rawPt (f s) = rawPt (g s)) := by
  have h := combine Bool.and
    ((signedCoord (hf.comp polyFirstFrame)).eq (signedCoord (hg.comp polyFirstFrame)))
    ((signedCoord (hf.comp polyAfterFrame)).eq (signedCoord (hg.comp polyAfterFrame)))
  convert h using 2 with s
  simp [rawPt, Prod.ext_iff]

private def hit (q l : Bits) := incident (rawPt q) (rawPt (firstFrame l)) (rawPt (afterFrame l))

private theorem polyHit : IsPolyTime fun s => hit (firstFrame s) (afterFrame s) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have ax := signedCoord (a.comp polyFirstFrame)
  have ay := signedCoord (a.comp polyAfterFrame)
  have qx := signedCoord (polyFirstFrame.comp polyFirstFrame)
  have qy := signedCoord (polyFirstFrame.comp polyAfterFrame)
  have bx := signedCoord (b.comp polyFirstFrame)
  have by' := signedCoord (b.comp polyAfterFrame)
  exact combine Bool.or (polyPointEq polyFirstFrame a)
    (combine Bool.and (polyNotB (polyPointEq a b))
      (((qx.sub ax).mul (by'.sub ay)).eq ((qy.sub ay).mul (bx.sub ax))))

/-! ### Rejecting repeated points -/

-- Drop the first point unless it occurs again. In the latter case the state is fixed,
-- so the loop cannot end on the empty list.
private def dropUnique (x : Bits) : Bits :=
  if anyF (fun a b => decide (rawPt a = rawPt b)) (firstFrame x) (afterFrame x) then x
  else afterFrame x

private def distinct (x : Bits) := (dropUnique^[(bitEncode x).length + 1] x).isEmpty

private theorem polyDistinct : IsPolyTime distinct := by
  have hs : IsPolyTime dropUnique :=
    polyIte (polyAnyF (P := fun a b => decide (rawPt a = rawPt b))
      (polyPointEq polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame)
      (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) polyAfterFrame
  exact (hs.iterate 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le x
    unfold dropUnique
    split <;> omega).comp polyIsEmpty

private theorem distinct_run (bs : List Bits) (k : ℕ) (hk : bs.length ≤ k) :
    (dropUnique^[k] (bs.map delimit).flatten).isEmpty ↔ (bs.map rawPt).Nodup := by
  induction bs generalizing k with
  | nil =>
    have he : dropUnique [] = [] := rfl
    simp [Function.iterate_fixed he]
  | cons b bs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.map_cons, List.flatten_cons, List.nodup_cons]
      have ht : anyF (fun a c => decide (rawPt a = rawPt c)) b (bs.map delimit).flatten ↔
          rawPt b ∈ bs.map rawPt := by
        simp only [anyF, undelimitBlocks_flatten_delimit, List.any_eq_true, decide_eq_true_eq,
          List.mem_map]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      by_cases hm : rawPt b ∈ bs.map rawPt
      · have he : dropUnique (delimit b ++ (bs.map delimit).flatten) =
            delimit b ++ (bs.map delimit).flatten := by simp [dropUnique, ht.mpr hm]
        rw [Function.iterate_fixed he]
        simp [hm, List.isEmpty_iff, ← List.length_eq_zero_iff, length_delimit]
      · have he : dropUnique (delimit b ++ (bs.map delimit).flatten) =
            (bs.map delimit).flatten := by simp [dropUnique, ht, hm]
        rw [Function.iterate_succ_apply, he, ih _ (by simpa using hk)]
        simp [hm]

private theorem distinct_decode {x : Bits} {ps : List Pt} (hx : bitDecode x = some ps) :
    distinct x ↔ (ps.map point).Nodup := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ps at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have eq : bs.map rawPt = ps.map point := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hb hm hx
    induction hf with
    | nil => rfl
    | cons h _ ih => simp [rawPt_decode h, ih]
  rw [distinct, ← eq, blocks_decode_sound hb]
  apply distinct_run
  rw [length_bitEncode_bits]
  have := length_le_length_flatten_delimit bs
  omega

/-! ### The verifier on raw words -/

private def verify (p : Bits × Bits) : Bool :=
  let x := p.1
  let w := p.2
  (bitDecode (α := CoveringPointsByLinesInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome && distinct (firstFrame x) &&
    !(afterFrame x).isEmpty && !frameLt (afterFrame x) w &&
    allF (fun c q => anyF hit q c) w (firstFrame x)

private theorem polyVerify : IsPolyTime verify := by
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hp := polyDecodable_prod hc hc
  have hi := polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat
  have hw := polyDecodable_list (polyDecodable_prod hp hp)
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have hl := hx.comp polyFirstFrame
  have hk := hx.comp polyAfterFrame
  have hall := polyAllF (P := fun c q => anyF hit q c)
    (polyAnyF polyHit polyAfterFrame polyFirstFrame) hy hl
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hw _ hy)) (hl.comp polyDistinct))
    (polyNotB (hk.comp polyIsEmpty))) (polyNotB (polyFrameLt hk hy))) hall
  apply polyFromRaw h
  intro p
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_decode {x w : Bits} {i : CoveringPointsByLinesInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) ↔ WellFormed i ∧ Covers i c := by
  obtain ⟨hp, hk⟩ := decode_pair_fields hx
  change some (decodeNat (afterFrame x)) = some i.2 at hk
  have he : allF (fun c q => anyF hit q c) w (firstFrame x) =
      i.1.all fun q => c.any fun l => incident (point q) (point l.1) (point l.2) := by
    refine allF_decode hp fun r q hr => anyF_decode hw fun b l hb => ?_
    rw [hit, rawPt_decode hr, rawPt_decode (decode_pair_fields hb).1,
      rawPt_decode (decode_pair_fields hb).2]
  have hne : afterFrame x ≠ [] ↔ i.2 ≠ 0 := by
    rw [← Option.some.inj hk]
    exact not_congr (decodeNat_eq_zero_iff _).symm
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    distinct_decode hp, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    hne, frameLt_decode hw, Option.some.inj hk, decide_eq_false_iff_not,
    not_lt, he, List.all_eq_true, List.any_eq_true, WellFormed, Covers, Nat.pos_iff_ne_zero,
    and_assoc]

/-! ### Bounding the certificate -/

-- Normalizing each of four payloads adds at most one bit before framing.
private theorem point_length {w : Bits} {a : Pt} (h : bitDecode w = some a) :
    (bitEncode a).length ≤ w.length + 9 := by
  have hn {s : Bits} {m : ℕ} (e : bitDecode s = some m) :
      (bitEncode m).length ≤ s.length + 1 := by
    change some (decodeNat s) = some m at e
    rw [← Option.some.inj e, BinaryNatEncoding.bitEncode_nat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
  have hz {s : Bits} {z : ℕ × ℕ} (e : bitDecode s = some z) :
      (bitEncode z).length ≤ s.length + 3 := by
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts e
    change (delimit (bitEncode z.1) ++ bitEncode z.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hn hp
    have := hn hr
    omega
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
  simp only [List.length_append, length_delimit]
  have := hz hp
  have := hz hr
  omega

private theorem certificate_length {x : Bits} {i : CoveringPointsByLinesInstance} {c : Cert}
    (hx : bitDecode x = some i) (hc : c.length ≤ i.1.length)
    (hm : ∀ l ∈ c, l.1 ∈ i.1 ∧ l.2 ∈ i.1) :
    (bitEncode c).length ≤ x.length * (6 * x.length + 57) := by
  have hp (a : Pt) (ha : a ∈ i.1) : (bitEncode a).length ≤ x.length + 9 := by
    let f (b : Pt) := (bitEncode b).length - 9
    have ht := sum_le_of_decode f (fun _ _ h => Nat.sub_le_iff_le_add.mpr (point_length h))
      (decode_pair_fields hx).1
    have h₁ := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)).trans ht
    have := length_frames x
    unfold f at h₁
    omega
  refine le_trans (b := c.length * (6 * x.length + 57)) ?_
    (Nat.mul_le_mul_right _ (hc.trans (decoded_fst_list_length_le hx)))
  clear hc
  induction c with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons l c ih =>
    have h := ih fun m h => hm m (List.mem_cons_of_mem _ h)
    obtain ⟨ha, hb⟩ := hm l List.mem_cons_self
    have := hp _ ha
    have := hp _ hb
    change (delimit (delimit (bitEncode l.1) ++ bitEncode l.2) ++ bitEncode c).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit]
    omega

/-- **COVERING POINTS BY LINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem coveringPointsByLines_mem_NP :
    coveringPointsByLinesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 57),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CoveringPointsByLinesInstance) x with
  | none => simp [coveringPointsByLinesDec, hx, verify]
  | some i =>
    simp only [coveringPointsByLinesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl, hm⟩ := short_cover hw.2 hf
      exact ⟨bitEncode c, by simpa using certificate_length hx hl hm,
        (verify_decode hx (bitDecode_bitEncode _)).mpr ⟨hw, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨hi, hc⟩ := (verify_decode hx hw).mp hv
        exact ⟨hi, feasible_of_covers hc⟩

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
