/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin

/-!
# MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP

The certificate lists one processor index per task. For each index occurring in the certificate,
the verifier scans the lengths and indices together, adding just the lengths assigned to that
processor. An idle processor needs no load check. For speed `a / b` the test on the accumulated
load `L` is `L * b ≤ K * a`, so the entire computation uses binary naturals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF

private abbrev Bits := List Bool
private abbrev Instance := MultiprocessorSchedulingSpeedFactorsInstance

private def total (ls js : List ℕ) (p : ℕ) : ℕ :=
  ((ls.zip js).map fun e => if e.2 = p then e.1 else 0).sum

-- Target processor, remaining lengths, remaining indices and accumulated load.
private def pack (p xs ys a : Bits) : Bits :=
  delimit p ++ (delimit xs ++ (delimit ys ++ a))

private def acc (s : Bits) := afterFrame (afterFrame (afterFrame s))

private def advance (s : Bits) : Bits :=
  let p := firstFrame s
  let xs := firstFrame (afterFrame s)
  let ys := firstFrame (afterFrame (afterFrame s))
  pack p (afterFrame xs) (afterFrame ys)
    (if decide (decodeNat (firstFrame ys) = decodeNat p) then
      encodeNat (decodeNat (acc s) + decodeNat (firstFrame xs)) else acc s)

private theorem polyAdvance : IsPolyTime advance := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hy := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha : IsPolyTime acc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  exact polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
    (polyPack (hy.comp polyAfterFrame) (polyIte (polyNatEq (hy.comp polyFirstFrame) polyFirstFrame)
      (polyEncodeAdd ha (hx.comp polyFirstFrame)) ha)))

-- Consuming one length frame pays for the extra bits in the accumulator. This also bounds
-- malformed states, for which the fields need not have been produced by `pack`.
private theorem advance_bound (s : Bits) : (advance s).length ≤ s.length + 6 := by
  have hs (a b : Bits) : (encodeNat (decodeNat a + decodeNat b)).length ≤
      a.length + b.length + 3 := by
    have h (u : Bits) : (decodeNat u).size ≤ u.length + 1 := by
      simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
        length_normalizeNat_le u
    have ha := Nat.size_le.mp ((h a).trans (show a.length + 1 ≤ a.length + b.length + 2 by omega))
    have hb := Nat.size_le.mp ((h b).trans (show b.length + 1 ≤ a.length + b.length + 2 by omega))
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
    omega
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_frames (firstFrame (afterFrame s))
  have := length_frames (firstFrame (afterFrame (afterFrame s)))
  have := hs (afterFrame (afterFrame (afterFrame s))) (firstFrame (firstFrame (afterFrame s)))
  simp only [advance, pack, acc, List.length_append, length_delimit]
  split <;> omega

private def loadBits (p xs ys : Bits) : Bits :=
  let s := pack p xs ys (encodeNat 0)
  acc (advance^[(bitEncode s).length + 1] s)

private theorem polyLoad {p x y : Bits → Bits} (hp : IsPolyTime p) (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => loadBits (p s) (x s) (y s) := by
  have hi := polyAdvance.iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := advance_bound s
    omega
  have ha : IsPolyTime acc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  exact (polyPack hp (polyPack hx (polyPack hy (polyConst (encodeNat 0))))).comp (hi.comp ha)

private theorem run_load (p : Bits) (xs ys : List Bits) (a k : ℕ)
    (hl : xs.length = ys.length) (hk : xs.length ≤ k) :
    acc (advance^[k] (pack p (xs.map delimit).flatten (ys.map delimit).flatten (encodeNat a))) =
      encodeNat (a + total (xs.map decodeNat) (ys.map decodeNat) (decodeNat p)) := by
  induction xs generalizing ys a k with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
    have hz : decodeNat [] = 0 := rfl
    have he : advance (pack p [] [] (encodeNat a)) = pack p [] [] (encodeNat a) := by
      simp [advance, acc, pack, hz]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he]
    simp [acc, pack, total]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        have h := ih ys (a + if decodeNat y = decodeNat p then decodeNat x else 0) k
          (by simpa using hl) (by simpa using hk)
        by_cases he : decodeNat y = decodeNat p <;>
          simpa [advance, pack, acc, total, he, Nat.add_assoc] using h

private theorem decode_load {x y : Bits} {ls js : List ℕ} (p : Bits)
    (hx : bitDecode x = some ls) (hy : bitDecode y = some js) (hl : ls.length = js.length) :
    decodeNat (loadBits p x y) = total ls js (decodeNat p) := by
  have hk := decoded_list_length_le hx
  rw [decode_list_nat] at hx hy
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [List.length_map] at hl hk
  rw [blocks_decode_sound hxs] at hk ⊢
  rw [blocks_decode_sound hys]
  unfold loadBits
  dsimp only
  rw [run_load _ _ _ _ _ hl, decode_encodeNat, Nat.zero_add]
  simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
  omega

private def speeds (x : Bits) := firstFrame (afterFrame x)
private def deadline (x : Bits) := afterFrame (afterFrame x)

private def validSpeed (_ s : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame s)) && !decide (decodeNat (firstFrame s) <
    decodeNat (afterFrame s))

private def valid (x : Bits) : Bool :=
  let u := frameAt [] (speeds x)
  (allF (fun _ b => decide (0 < decodeNat b)) [] (firstFrame x) &&
    frameLt [] (speeds x) && decide (0 < decodeNat (deadline x))) &&
    allF validSpeed [] (speeds x) && decide (decodeNat (firstFrame u) = decodeNat (afterFrame u))

private def fits (c p : Bits) : Bool :=
  let x := firstFrame c
  let s := frameAt p (speeds x)
  frameLt p (speeds x) && decide (decodeNat (loadBits p (firstFrame x) (afterFrame c)) *
    decodeNat (afterFrame s) ≤ decodeNat (deadline x) * decodeNat (firstFrame s))

private def verify (x w : Bits) : Bool :=
  (bitDecode (α := Instance) x).isSome && (bitDecode (α := List ℕ) w).isSome &&
    valid x && all2 (fun _ _ _ => true) [] (firstFrame x) w &&
    allF fits (delimit x ++ w) w

private theorem polyValid : IsPolyTime valid := by
  have hz := polyConst []
  have hs : IsPolyTime speeds := polyAfterFrame.comp polyFirstFrame
  have hu := polyFrameAt hz hs
  have hd := polyAfterFrame.comp polyAfterFrame
  have hv : IsPolyTime fun s => validSpeed (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt hz hd)
      (polyNotB (polyNatLt (polyAfterFrame.comp polyFirstFrame) hd))
  have hl := polyAllF (P := fun _ b => decide (0 < decodeNat b)) (polyNatLt hz polyAfterFrame)
    hz polyFirstFrame
  have hm := combine Bool.and (combine Bool.and hl (polyFrameLt hz hs)) (polyNatLt hz hd)
  exact combine Bool.and (combine Bool.and hm (polyAllF (P := validSpeed) hv hz hs))
    (polyNatEq (hu.comp polyFirstFrame) (hu.comp polyAfterFrame))

private theorem polyFits : IsPolyTime fun s => fits (firstFrame s) (afterFrame s) := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hs := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hu := polyFrameAt polyAfterFrame hs
  have hl := polyLoad polyAfterFrame (hx.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
  exact combine Bool.and (polyFrameLt polyAfterFrame hs) (polyNatMulLe hl (hu.comp polyAfterFrame)
    ((hx.comp polyAfterFrame).comp polyAfterFrame) (hu.comp polyFirstFrame))

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => verify q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hls := polyDecodable_list hn
  have hi := polyDecodable_prod hls (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have he := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) (hx.comp polyFirstFrame) hw
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hls _ hw)) (hx.comp polyValid)) he)
    (polyAllF (P := fits) polyFits (polyPack hx hw) hw)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify x w
  simp [unframeBits_encode]

private theorem valid_iff {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    valid x = true ↔ WellFormed i := by
  obtain ⟨ls, ss, k⟩ := i
  obtain ⟨hl, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hd⟩ := decode_pair_fields hr
  have hk : decodeNat (deadline x) = k := Option.some.inj hd
  have h₁ := allF_decode (P := fun _ b => decide (0 < decodeNat b)) (c := [])
    (Q := fun n => decide (0 < n)) hl (fun _ _ e => by
      rw [show decodeNat _ = _ from Option.some.inj e])
  have h₂ := allF_decode (P := validSpeed) (c := [])
    (Q := fun s => decide (0 < s.2) && !decide (s.1 < s.2)) hs (by
      rintro b ⟨a, d⟩ hb
      obtain ⟨ha, hd⟩ := decode_pair_fields hb
      simp only [validSpeed, show decodeNat (firstFrame b) = a from Option.some.inj ha,
        show decodeNat (afterFrame b) = d from Option.some.inj hd])
  have hz : decodeNat [] = 0 := rfl
  unfold valid speeds
  rw [hk]
  simp only [h₁, h₂, frameLt_decode hs, hz, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, WellFormed, MultiprocessorScheduling.WellFormed, toMultiprocessorScheduling]
  by_cases h : 0 < ss.length
  · have hb := frameAt_decode hs (j := []) (by rw [hz]; exact h)
    simp only [hz] at hb
    obtain ⟨ha, hd⟩ := decode_pair_fields hb
    have he : ss.head? = some ss[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]
    simp [show decodeNat (firstFrame _) = _ from Option.some.inj ha,
      show decodeNat (afterFrame _) = _ from Option.some.inj hd, he, and_assoc]
  · simp [h]

private def within (i : Instance) (js : List ℕ) (j : ℕ) : Prop :=
  ∃ h : j < i.2.1.length, total i.1 js j * (i.2.1[j]'h).2 ≤ i.2.2 * (i.2.1[j]'h).1

private theorem fits_iff {x w : Bits} {i : Instance} {js : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some js) (hl : i.1.length = js.length)
    (p : Bits) : fits (delimit x ++ w) p = true ↔ within i js (decodeNat p) := by
  obtain ⟨hls, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hd⟩ := decode_pair_fields hr
  have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hd
  unfold fits speeds deadline within
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
    frameLt_decode hs, decode_load p hls hw hl, hk]
  by_cases hp : decodeNat p < i.2.1.length
  · obtain ⟨ha, hb⟩ := decode_pair_fields (frameAt_decode hs hp)
    simp [hp, show decodeNat (firstFrame _) = _ from Option.some.inj ha,
      show decodeNat (afterFrame _) = _ from Option.some.inj hb]
  · simp [hp]

private theorem verify_iff {x w : Bits} {i : Instance} {js : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some js) :
    verify x w = true ↔ WellFormed i ∧ i.1.length = js.length ∧ ∀ j ∈ js, within i js j := by
  classical
  have he := all2_decode (P := fun _ _ _ => true) (c := []) (Q := fun _ _ => true)
    (decode_pair_fields hx).1 hw (by intros; rfl)
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, he, Bool.and_eq_true,
    valid_iff hx, decide_eq_true_eq, List.all_eq_true, implies_true, and_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hl => ?_
  rw [allF_decode (Q := fun j => decide (within i js j)) hw (by
    intro p j hj
    have hj' : decodeNat p = j := Option.some.inj hj
    subst j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact fits_iff hx hw hl p)]
  simp

private def indices {n m : ℕ} (f : Fin n → Fin m) := List.ofFn fun t => (f t).val

private theorem total_indices (ls : List ℕ) {m : ℕ} (f : Fin ls.length → Fin m) (p : Fin m) :
    total ls (indices f) p.val = ∑ t ∈ Finset.univ.filter (fun t => f t = p), ls.get t := by
  rw [Finset.sum_filter, ← List.sum_ofFn]
  unfold total indices
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp [List.getElem_zip, Fin.ext_iff]

private theorem feasible_iff (i : Instance) (hi : WellFormed i) :
    MultiprocessorSchedulingSpeedFactorsFeasible i ↔
      ∃ f : Fin i.1.length → Fin i.2.1.length, ∀ j ∈ indices f, within i (indices f) j := by
  change (∃ f : Fin i.1.length → Fin i.2.1.length, ∀ p,
    (∑ t ∈ Finset.univ.filter (fun t => f t = p), (i.1.get t : ℚ)) / speed i p ≤ i.2.2) ↔ _
  refine exists_congr fun f => ?_
  have hc (p : Fin i.2.1.length) :
      (∑ t ∈ Finset.univ.filter (fun t => f t = p), (i.1.get t : ℚ)) / speed i p ≤ i.2.2 ↔
        within i (indices f) p.val := by
    obtain ⟨hb, hba⟩ := hi.2.1 _ (List.get_mem i.2.1 p)
    have ha : (0 : ℚ) < (i.2.1.get p).1 := by exact_mod_cast hb.trans_le hba
    rw [speed, div_div_eq_mul_div, div_le_iff₀ ha, ← Nat.cast_sum, ← total_indices i.1 f p]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact ⟨fun h => ⟨p.isLt, h⟩, fun ⟨_, h⟩ => h⟩
  constructor
  · intro h j hj
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hj
    exact (hc (f t)).mp (h (f t))
  · intro h p
    apply (hc p).mpr
    by_cases hp : p.val ∈ indices f
    · exact h _ hp
    · refine ⟨p.isLt, ?_⟩
      have hz : total i.1 (indices f) p.val = 0 := by
        rw [total_indices i.1 f p]
        apply Finset.sum_eq_zero
        intro t ht
        exact (hp (List.mem_ofFn.mpr ⟨t, congrArg Fin.val (Finset.mem_filter.mp ht).2⟩)).elim
      simp [hz]

private theorem sound {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hv : verify x w = true) : WellFormed i ∧ MultiprocessorSchedulingSpeedFactorsFeasible i := by
  have hw : (bitDecode (α := List ℕ) w).isSome := by
    simp only [verify, Bool.and_eq_true] at hv
    exact hv.1.1.1.2
  obtain ⟨js, hj⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨hi, hl, hall⟩ := (verify_iff hx hj).mp hv
  have hbound (j : ℕ) (hj : j ∈ js) : j < i.2.1.length := (hall j hj).choose
  let f : Fin i.1.length → Fin i.2.1.length := fun t =>
    ⟨js[t.val]'(hl ▸ t.isLt), hbound _ (List.getElem_mem _)⟩
  have he : indices f = js := by
    unfold indices
    apply List.ext_getElem (by simp [hl])
    intro t h₁ h₂
    rw [List.getElem_ofFn]
  exact ⟨hi, (feasible_iff i hi).mpr ⟨f, by rw [he]; exact hall⟩⟩

/-- **MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorSchedulingSpeedFactors_mem_NP :
    multiprocessorSchedulingSpeedFactorsDec ∈ Cslib.Complexity.NP := by
  open Polynomial in
    refine ⟨X * (2 * X + 1), fun q => verify q.1 q.2, polyVerify, fun x => ?_⟩
  unfold multiprocessorSchedulingSpeedFactorsDec
  cases hx : bitDecode (α := Instance) x with
  | none => simp [verify, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨f, h⟩ := (feasible_iff i hi).mp hf
      refine ⟨bitEncode (indices f), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hi, by simp [indices], h⟩⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      apply bounded_nat_list_encode_length_le
      · simpa [indices] using decoded_fst_list_length_le hx
      · intro j hj
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hj
        exact (f t).isLt.trans_le (decoded_middle_list_length_le hx)
    · rintro ⟨w, _, hw⟩
      exact sound hx hw

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
