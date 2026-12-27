/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# QUADRATIC DIOPHANTINE EQUATIONS belongs to NP

A certificate for an instance $(a, b, c)$ is a pair $(x, y)$ of natural numbers. The verifier reads
the five numbers from the binary payloads of the raw instance and the raw certificate. It checks
that the instance decodes, that the five payloads are nonempty, so that the five numbers are
positive, and that $c = a x x + b y$, computing the products and the sum with the binary arithmetic
of `CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic`. A solution has
$x \le a x^2 \le c$ and $y \le b y \le c$, so it has a certificate of at most $3n + 4$ bits on an
input of $n$ bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- The check on a raw instance `s = (a, b, c)` and a raw certificate `w = (x, y)`: the instance
-- decodes, the five payloads are nonempty, and `c = a x x + b y`.
private def check (s w : List Bool) : Bool :=
  (bitDecode (α := QuadraticDiophantineEquationsInstance) s).isSome &&
    !(firstFrame s).isEmpty && !(firstFrame (afterFrame s)).isEmpty &&
    !(afterFrame (afterFrame s)).isEmpty && !(firstFrame w).isEmpty && !(afterFrame w).isEmpty &&
    decide (decodeNat (afterFrame (afterFrame s)) =
      decodeNat (firstFrame s) * decodeNat (firstFrame w) * decodeNat (firstFrame w) +
        decodeNat (firstFrame (afterFrame s)) * decodeNat (afterFrame w))

/-- **QUADRATIC DIOPHANTINE EQUATIONS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem quadraticDiophantineEquations_mem_NP :
    quadraticDiophantineEquationsDec ∈ Cslib.Complexity.NP := by
  -- A payload is nonempty exactly when the number it encodes is positive.
  have pos (p : List Bool) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    cases p <;> simp
  refine ⟨Polynomial.C 3 * Polynomial.X + Polynomial.C 4, fun q => check q.1 q.2, ?_, fun x => ?_⟩
  · -- The check runs in polynomial time on the encoding of the pair.
    have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
    have hs := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have ha := hs.comp polyFirstFrame
    have hb := (hs.comp polyAfterFrame).comp polyFirstFrame
    have hc := (hs.comp polyAfterFrame).comp polyAfterFrame
    have hx := hw.comp polyFirstFrame
    have hy := hw.comp polyAfterFrame
    have hd := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat) _ hs
    have he := polyNatEq hc (polyEncodeAdd (polyEncodeMul (polyEncodeMul ha hx) hx)
      (polyEncodeMul hb hy))
    have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and hd (polyNotB (ha.comp polyIsEmpty)))
        (polyNotB (hb.comp polyIsEmpty))) (polyNotB (hc.comp polyIsEmpty)))
        (polyNotB (hx.comp polyIsEmpty))) (polyNotB (hy.comp polyIsEmpty))) he
    refine polyFromRaw h fun q => ?_
    rw [show bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
      decode_encodeNat, check]
  · cases hi : bitDecode (α := QuadraticDiophantineEquationsInstance) x with
    | none => simp [quadraticDiophantineEquationsDec, hi, check]
    | some i =>
      obtain ⟨a, b, c⟩ := i
      obtain ⟨ha, hr⟩ := decode_pair_fields hi
      obtain ⟨hb, hc⟩ := decode_pair_fields hr
      have ea : decodeNat (firstFrame x) = a := Option.some.inj ha
      have eb : decodeNat (firstFrame (afterFrame x)) = b := Option.some.inj hb
      have ec : decodeNat (afterFrame (afterFrame x)) = c := Option.some.inj hc
      simp only [quadraticDiophantineEquationsDec, hi, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ha₀, hb₀, hc₀⟩, u, v, hu, hv, huv⟩
        refine ⟨bitEncode (u, v), ?_, ?_⟩
        · -- `u ≤ c` and `v ≤ c`, and `c` takes at most one bit more than its raw payload.
          have hu' : u ≤ c := by nlinarith
          have hv' : v ≤ c := by nlinarith
          have hlc : c.size ≤ x.length + 1 := by
            rw [← ec, ← BinaryNatEncoding.length_encodeNat,
              ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
            have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
            have h₂ := length_afterFrame_le (afterFrame x)
            have h₃ := length_afterFrame_le x
            omega
          have h₁ := Nat.size_le_size hu'
          have h₂ := Nat.size_le_size hv'
          change (delimit (encodeNat u) ++ encodeNat v).length ≤ _
          simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        · change check x (delimit (encodeNat u) ++ encodeNat v) = true
          simp only [check, hi, Option.isSome_some, firstFrame_delimit, afterFrame_delimit,
            Bool.true_and, Bool.and_eq_true, pos, decode_encodeNat, ea, eb, ec, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨ha₀, hb₀⟩, hc₀⟩, hu⟩, hv⟩, ?_⟩
          dsimp only at huv
          rw [← huv]
          ring
      · rintro ⟨w, -, hw⟩
        simp only [check, hi, Option.isSome_some, Bool.true_and, Bool.and_eq_true, pos, ea, eb,
          ec, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨ha₀, hb₀⟩, hc₀⟩, hu⟩, hv⟩, huv⟩ := hw
        refine ⟨⟨ha₀, hb₀, hc₀⟩, decodeNat (firstFrame w), decodeNat (afterFrame w), hu, hv, ?_⟩
        dsimp only
        rw [huv]
        ring

end MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations
