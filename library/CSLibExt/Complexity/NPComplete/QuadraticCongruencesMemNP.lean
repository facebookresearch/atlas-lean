/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# QUADRATIC CONGRUENCES belongs to NP

The certificate gives a positive root `x < c` and two quotients `p` and `q`. Checking
`x² + b * p = a + b * q` avoids division. When the congruence holds, take `p = a / b` and
`q = x² / b`. Their binary lengths are bounded by those of `a` and `x²`, respectively.

For multiplication we scan one factor from the low bit up. The two registers hold the shifted
other factor `y` and the partial product plus `y`. Keeping this offset bounds the growth of
both registers by a constant number of bits per step, even when a set bit follows many zeros.
We cancel the offsets by adding them on opposite sides of the verifier's equality.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw Bits)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Binary arithmetic -/

-- The target of the PARTITION reduction is the sum of the input list, including when its
-- payloads are noncanonical. Feed it a list of length two.
private theorem polyBinaryAdd {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => encodeNat (decodeNat (f s) + decodeNat (g s)) := by
  have h := ((polyPack hf (hg.comp polyDelimit)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert h using 2 with s
  have hd : bitDecode (α := List ℕ) (delimit (f s) ++ delimit (g s)) =
      some [decodeNat (f s), decodeNat (g s)] := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat]
    have hu := undelimitBlocks_flatten_delimit [f s, g s]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hu
    rw [hu]
    rfl
  simp [Function.comp_def, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

-- A state consists of the unprocessed bits, the shifted factor and the offset accumulator.
-- The guard discards invalid states, so the growth bound holds on *every* raw input.
private def mulStep (s : Bits) : Bits :=
  let xs := firstFrame s
  let y := decodeNat (firstFrame (afterFrame s))
  let z := decodeNat (afterFrame (afterFrame s))
  if decide (z < y) then [] else
    delimit xs.tail ++ (delimit (encodeNat (y + y)) ++
      encodeNat (z + (if xs.headD false then y + y else y)))

private theorem polyMulStep : IsPolyTime mulStep := by
  have hy := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  have hd := polyBinaryAdd hy hy
  have h := polyIte (polyNatLt hz hy) (polyConst [])
    (polyPack (polyFirstFrame.comp polyTail) (polyPack hd
      (polyIte (polyHead polyFirstFrame) (polyBinaryAdd hz hd) (polyBinaryAdd hz hy))))
  convert h using 2 with s
  simp only [mulStep, Function.comp_apply, decode_encodeNat]
  split_ifs <;> rfl

private theorem length_mulStep (s : Bits) : (mulStep s).length ≤ s.length + 10 := by
  let u := firstFrame (afterFrame s)
  let v := afterFrame (afterFrame s)
  have hu := length_normalizeNat_le u
  have hv := length_normalizeNat_le v
  simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hu hv
  have hy := Nat.size_le.mp hu
  have hz := Nat.size_le.mp hv
  have hd : (decodeNat u + decodeNat u).size ≤ u.length + 2 := by
    rw [Nat.size_le, pow_succ]
    omega
  change (if decide (decodeNat v < decodeNat u) then ([] : Bits) else
    delimit (firstFrame s).tail ++ (delimit (encodeNat (decodeNat u + decodeNat u)) ++
      encodeNat (decodeNat v + (if (firstFrame s).headD false then
        decodeNat u + decodeNat u else decodeNat u)))).length ≤ _
  split
  · simp
  next h =>
    simp only [decide_eq_true_eq, not_lt] at h
    have ha : (decodeNat v + (if (firstFrame s).headD false then
        decodeNat u + decodeNat u else decodeNat u)).size ≤ v.length + 3 := by
      rw [Nat.size_le, pow_succ, pow_succ]
      split <;> omega
    have h₁ := length_frames s
    have h₂ : 2 * u.length + v.length ≤ (afterFrame s).length := length_frames _
    simp only [List.length_append, length_delimit, List.length_tail,
      BinaryNatEncoding.length_encodeNat]
    omega

private def registers (xs : Bits) (y a : ℕ) : Bits :=
  delimit xs ++ (delimit (encodeNat y) ++ encodeNat (y + a))

private theorem mulStep_registers (xs : Bits) (y a : ℕ) :
    mulStep (registers xs y a) =
      registers xs.tail (y + y) (if xs.headD false then a + y else a) := by
  simp only [mulStep, registers, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    decide_eq_true_eq, Nat.not_lt.mpr (Nat.le_add_right y a), ↓reduceIte]
  split <;> simp [add_comm, add_left_comm]

-- Once the remaining bits run out, further iterations still double the offset, but the
-- difference of the two registers stays fixed.
private theorem mulStep_run (k : ℕ) (xs : Bits) (y a : ℕ) (hk : xs.length ≤ k) :
    ∃ d, mulStep^[k] (registers xs y a) = registers [] d (a + bitsVal xs * y) := by
  induction k generalizing xs y a with
  | zero =>
    have : xs = [] := by simpa using hk
    subst xs
    exact ⟨y, by simp [bitsVal]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, mulStep_registers]
    obtain ⟨d, hd⟩ := ih xs.tail (y + y) (if xs.headD false then a + y else a)
      (by simp only [List.length_tail]; omega)
    refine ⟨d, hd.trans ?_⟩
    congr 1
    cases xs with
    | nil => simp [bitsVal]
    | cons b xs => cases b <;> simp [bitsVal, List.headD] <;> ring

-- Represent a product by two polynomial-time maps, the offset and the offset plus the product.
private theorem polyOffsetProduct {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    ∃ lo hi : Bits → Bits, IsPolyTime lo ∧ IsPolyTime hi ∧
      ∀ s, decodeNat (hi s) = decodeNat (lo s) + decodeNat (f s) * decodeNat (g s) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hi := polyPack (hf.comp hn) (polyPack (hg.comp hn) (hg.comp hn))
  have hr := hi.comp (IsPolyTime.iterate polyMulStep 30 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_mulStep s
    omega)
  refine ⟨_, _, (hr.comp polyAfterFrame).comp polyFirstFrame,
    (hr.comp polyAfterFrame).comp polyAfterFrame, fun s => ?_⟩
  let xs := encodeNat (decodeNat (f s))
  let y := decodeNat (g s)
  let t := registers xs y 0
  have hk : xs.length ≤ (bitEncode t).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [t, registers, List.length_append, length_delimit]
    omega
  obtain ⟨d, hd⟩ := mulStep_run _ xs y 0 hk
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  change decodeNat (afterFrame (afterFrame (mulStep^[(bitEncode t).length + 1] t))) =
    decodeNat (firstFrame (afterFrame (mulStep^[(bitEncode t).length + 1] t))) + _
  rw [show mulStep^[(bitEncode t).length + 1] t = _ from hd]
  simp [registers, xs, y, bitsVal_encodeNat]

/-! ### The verifier -/

private theorem polyBalance {a b x p q : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hx : IsPolyTime x) (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => decide (decodeNat (x s) ^ 2 + decodeNat (b s) * decodeNat (p s) =
      decodeNat (a s) + decodeNat (b s) * decodeNat (q s)) := by
  obtain ⟨_, _, lx, ux, ex⟩ := polyOffsetProduct hx hx
  obtain ⟨_, _, lp, up, ep⟩ := polyOffsetProduct hb hp
  obtain ⟨_, _, lq, uq, eq⟩ := polyOffsetProduct hb hq
  have h := polyNatEq (polyBinaryAdd (polyBinaryAdd ux up) lq)
    (polyBinaryAdd (polyBinaryAdd (polyBinaryAdd ha uq) lx) lp)
  convert h using 2 with s
  simp only [decode_encodeNat, ex, ep, eq, pow_two, decide_eq_decide]
  omega

-- Only the input needs to decode. Even a truncated certificate yields three candidate numbers;
-- accepting them still requires all the inequalities and the exact arithmetic identity.
private def fields (s : Bits) : ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    decodeNat (afterFrame (afterFrame s)))

private theorem fields_eq {s : Bits} {i : ℕ × ℕ × ℕ} (h : bitDecode s = some i) :
    fields s = i := by
  obtain ⟨a, b, c⟩ := i
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (Option.some.inj hc))

private def verify (r : Bits × Bits) : Bool :=
  let i := fields r.1
  let w := fields r.2
  (bitDecode (α := QuadraticCongruencesInstance) r.1).isSome &&
    (decide (0 < i.1) && (decide (0 < i.2.1) && decide (0 < i.2.2))) &&
    (decide (0 < w.1) && decide (w.1 < i.2.2) &&
      decide (w.1 ^ 2 + i.2.1 * w.2.1 = i.1 + i.2.1 * w.2.2))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hi := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ha := hi.comp polyFirstFrame
  have hb := (hi.comp polyAfterFrame).comp polyFirstFrame
  have hc := (hi.comp polyAfterFrame).comp polyAfterFrame
  have hx := hw.comp polyFirstFrame
  have hp := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hq := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hd : PolyDecodable QuadraticCongruencesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hz := polyConst []
  have h := combine Bool.and (combine Bool.and (hd _ hi) (combine Bool.and (polyNatLt hz ha)
    (combine Bool.and (polyNatLt hz hb) (polyNatLt hz hc))))
    (combine Bool.and (combine Bool.and (polyNatLt hz hx) (polyNatLt hx hc))
      (polyBalance ha hb hx hp hq))
  refine polyFromRaw h fun ⟨s, w⟩ => ?_
  rw [show bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_iff {s : Bits} {i : QuadraticCongruencesInstance}
    (h : bitDecode s = some i) (w : Bits) :
    verify (s, w) = true ↔ WellFormed i ∧
      (0 < (fields w).1 ∧ (fields w).1 < i.2.2) ∧
      (fields w).1 ^ 2 + i.2.1 * (fields w).2.1 = i.1 + i.2.1 * (fields w).2.2 := by
  simp [verify, h, fields_eq h, WellFormed]

-- The outer two fields are framed. Normalizing a noncanonical natural adds at most one bit.
private theorem short_certificate {s : Bits} {a b c : ℕ}
    (h : bitDecode s = some (a, b, c)) {x : ℕ} (hx : x < c) :
    (bitEncode (x, a / b, x ^ 2 / b)).length ≤ 6 * (s.length + 1) + 2 := by
  obtain ⟨u, r, rfl, hu, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨v, t, rfl, -, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have ha := length_normalizeNat_le u
  have hc := length_normalizeNat_le t
  rw [normalizeNat_eq_encode_decode, show decodeNat u = a from Option.some.inj hu,
    BinaryNatEncoding.length_encodeNat] at ha
  rw [normalizeNat_eq_encode_decode, show decodeNat t = c from Option.some.inj ht,
    BinaryNatEncoding.length_encodeNat] at hc
  have hx' := Nat.size_le_size hx.le
  have hp := Nat.size_le_size (Nat.div_le_self a b)
  have hq := Nat.size_le_size (Nat.div_le_self (x ^ 2) b)
  have hs : (x ^ 2).size ≤ x.size + x.size := by
    rw [Nat.size_le, pow_add, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self x)
  change (delimit (encodeNat x) ++ (delimit (encodeNat (a / b)) ++
    encodeNat (x ^ 2 / b))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

/-- **QUADRATIC CONGRUENCES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quadraticCongruences_mem_NP :
    quadraticCongruencesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨6 * (Polynomial.X + 1) + 2, verify, polyVerify, fun s => ?_⟩
  cases h : bitDecode (α := QuadraticCongruencesInstance) s with
  | none => simp [quadraticCongruencesDec, verify, h]
  | some i =>
    obtain ⟨a, b, c⟩ := i
    simp only [quadraticCongruencesDec, h, decide_eq_true_eq, verify_iff h]
    constructor
    · rintro ⟨hw, x, hx, hxc, hm⟩
      refine ⟨bitEncode (x, a / b, x ^ 2 / b), by simpa using short_certificate h hxc, hw, ?_⟩
      rw [fields_eq (bitDecode_bitEncode _)]
      refine ⟨⟨hx, hxc⟩, ?_⟩
      change x ^ 2 % b = a % b at hm
      change x ^ 2 + b * (a / b) = a + b * (x ^ 2 / b)
      have := Nat.mod_add_div (x ^ 2) b
      have := Nat.mod_add_div a b
      omega
    · rintro ⟨w, -, hw, ⟨hx, hxc⟩, he⟩
      refine ⟨hw, (fields w).1, hx, hxc, ?_⟩
      simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using congrArg (· % b) he

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences
