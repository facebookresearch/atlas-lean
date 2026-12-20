/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# The polynomial-time kit: magnitudes of natural numbers and the successor

A natural number is less than two to the power of the length of its canonical encoding, and so is
every element of an encoded list of natural numbers. These bounds turn bounds on encoding lengths
into bounds on values, for instance on the vertices or indices an algorithm reads from its input.
The module also records that the successor map is polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding

variable {α : Type} [BitstringEncoding α]

/-- **A natural number is below two to its encoding length.** $n < 2^{|e(n)|}$. -/
theorem lt_two_pow_length_bitEncode (n : ℕ) : n < 2 ^ (bitEncode n).length := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.lt_size_self n

/-- **Elements of a list of naturals are below two to its encoding length.** If $n$ is an element
of a list $l$ of natural numbers, then $n < 2^{|e(l)|}$. -/
theorem lt_two_pow_length_of_mem {n : ℕ} {l : List ℕ} (h : n ∈ l) :
    n < 2 ^ (bitEncode l).length := by
  have h1 := lt_two_pow_length_bitEncode n
  have h2 := length_bitEncode_le_of_mem h
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega))

/-! ### The successor -/

/-- **The successor is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f : \alpha \to \mathbb{N}$ is polynomial-time computable, then so is $a \mapsto f(a) + 1$. -/
theorem polySuccNat [Decodable α] {f : α → ℕ} (hf : IsPolyTime f) :
    IsPolyTime fun a => f a + 1 :=
  polyAddNat hf (isPolyTime_const 1)

end Cslib.Complexity.PolyTimeKit
