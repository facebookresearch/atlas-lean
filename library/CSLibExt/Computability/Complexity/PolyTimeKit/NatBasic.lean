/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The polynomial-time kit: basic arithmetic on natural numbers

Closure lemmas for `MetaMathlibExt.ComplexityTheory.IsPolyTime` of addition, multiplication,
comparisons, `min`, halving and parity on natural numbers in Mathlib's binary encoding
(`Computability.encodeNat`, least significant bit first). They wrap the raw bit-string lemmas
`polyEncodeAdd`, `polyEncodeMul`, `polyNatLt` and `polyNatEq` of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`; halving drops the first bit of the encoding and
the remainder modulo two reads it.

Each lemma is stated for maps out of a polynomial-time decodable type, so that the operations
compose: if `f` and `g` are polynomial-time then so is `fun a => f a + g a`.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

variable {α : Type} [BitstringEncoding α]

private theorem bitEncode_nat_pair (p : ℕ × ℕ) :
    bitEncode p = delimit (encodeNat p.1) ++ encodeNat p.2 := rfl

/-- **Addition is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is $a \mapsto f(a) + g(a)$.
-/
theorem polyAddNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a + g a :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => p.1 + p.2) (polyProd hf hg)
    (polyEncoded (polyEncodeAdd polyFirstFrame polyAfterFrame) fun p => by
      simp only [bitEncode_nat_pair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
      rfl)

/-- **Multiplication is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is $a \mapsto f(a) g(a)$. -/
theorem polyMulNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a * g a :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => p.1 * p.2) (polyProd hf hg)
    (polyEncoded (polyEncodeMul polyFirstFrame polyAfterFrame) fun p => by
      simp only [bitEncode_nat_pair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
      rfl)

/-- **The strict order test is polynomial-time.** Let $\alpha$ be a polynomial-time decodable
type. If $f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is the test
$a \mapsto [f(a) < g(a)]$. -/
theorem polyLtNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a < g a) :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (polyProd hf hg)
    (polyFromRaw (polyNatLt polyFirstFrame polyAfterFrame) fun p => by
      simp only [bitEncode_nat_pair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat])

/-- **The order test is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is the test
$a \mapsto [f(a) \le g(a)]$. -/
theorem polyLeNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a ≤ g a) := by
  convert polyNot (polyLtNat hg hf) using 2 with a
  by_cases h : f a ≤ g a
  · have h' : ¬ g a < f a := Nat.not_lt.mpr h
    simp [h, h']
  · have h' : g a < f a := Nat.lt_of_not_le h
    simp [h, h']

/-- **The equality test is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type.
If $f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is the test
$a \mapsto [f(a) = g(a)]$. -/
theorem polyEqNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a = g a) :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (polyProd hf hg)
    (polyFromRaw (polyNatEq polyFirstFrame polyAfterFrame) fun p => by
      simp only [bitEncode_nat_pair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat])

/-- **The minimum is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is
$a \mapsto \min(f(a), g(a))$. -/
theorem polyMinNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => min (f a) (g a) := by
  convert polyIf (polyLeNat hf hg) hf hg using 2 with a
  simp [min_def]



/-! ### Halving and parity -/

/-- **Halving is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is polynomial-time computable,
then so is $a \mapsto \lfloor f(a) / 2 \rfloor$. -/
theorem polyDiv2Nat {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => f a / 2 :=
  IsPolyTime.comp (g := fun n : ℕ => n / 2) hf (polyEncoded polyTail fun n =>
    Cslib.Complexity.Karp.SSVerify.tail_encodeNat n)

/-- **The remainder modulo two is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is
polynomial-time computable, then so is $a \mapsto f(a) \bmod 2$. -/
theorem polyMod2Nat {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => f a % 2 :=
  IsPolyTime.comp (g := fun n : ℕ => n % 2) hf
    (polyEncoded (polyIte (polyHead isPolyTime_id) (polyConst [true]) (polyConst [])) fun n => by
      change (if (encodeNat n).headD false then [true] else []) = encodeNat (n % 2)
      rw [Cslib.Complexity.Karp.SSVerify.headD_encodeNat]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl)

end Cslib.Complexity.PolyTimeKit
