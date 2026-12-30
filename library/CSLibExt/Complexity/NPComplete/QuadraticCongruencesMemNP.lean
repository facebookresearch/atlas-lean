/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# QUADRATIC CONGRUENCES belongs to NP

The certificate gives a positive root `x < c` and two quotients `p` and `q`. Checking
`x² + b * p = a + b * q` avoids division. When the congruence holds, take `p = a / b` and
`q = x² / b`. Their binary lengths are bounded by those of `a` and `x²`, respectively.

`polyEncodeMul` and `polyEncodeAdd` show that both sides can be computed in polynomial time,
even on noncanonical binary payloads. `polyNatEq` gives the final comparison.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF

/-! ### The verifier -/

-- Only the input needs to decode. Even a truncated certificate yields three candidate numbers;
-- accepting them still requires all the inequalities and the exact arithmetic identity.
private def fields (s : List Bool) : ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    decodeNat (afterFrame (afterFrame s)))

private theorem fields_eq {s : List Bool} {i : ℕ × ℕ × ℕ} (h : bitDecode s = some i) :
    fields s = i := by
  obtain ⟨a, b, c⟩ := i
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (Option.some.inj hc))

private def verify (r : List Bool × List Bool) : Bool :=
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
  have hz : IsPolyTime (fun _ : List Bool => ([] : List Bool)) := PolyTime.const []
  have hbalance := polyNatEq (polyEncodeAdd (polyEncodeMul hx hx) (polyEncodeMul hb hp))
    (polyEncodeAdd ha (polyEncodeMul hb hq))
  simp only [decode_encodeNat, ← pow_two] at hbalance
  have h := combine Bool.and (combine Bool.and (hd _ hi) (combine Bool.and (polyNatLt hz ha)
    (combine Bool.and (polyNatLt hz hb) (polyNatLt hz hc))))
    (combine Bool.and (combine Bool.and (polyNatLt hz hx) (polyNatLt hx hc)) hbalance)
  refine polyEncoded (h.comp isPolyTime_singleton) fun ⟨s, w⟩ => ?_
  rw [show bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_iff {s : List Bool} {i : QuadraticCongruencesInstance}
    (h : bitDecode s = some i) (w : List Bool) :
    verify (s, w) = true ↔ WellFormed i ∧
      (0 < (fields w).1 ∧ (fields w).1 < i.2.2) ∧
      (fields w).1 ^ 2 + i.2.1 * (fields w).2.1 = i.1 + i.2.1 * (fields w).2.2 := by
  simp [verify, h, fields_eq h, WellFormed]

-- The outer two fields are framed. Normalizing a noncanonical natural adds at most one bit.
private theorem short_certificate {s : List Bool} {a b c : ℕ}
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
