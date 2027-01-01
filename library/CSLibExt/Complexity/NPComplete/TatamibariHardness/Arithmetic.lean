/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time arithmetic on unary coordinates

Convert the two arguments to binary, apply a polynomial-time binary operation,
and convert back using the first unary argument as a bound on the result.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.PolyCount

open MetaMathlibExt ComplexityTheory BitstringEncoding FrameLoop BinaryNatArith

variable {a b : List Bool → ℕ}

private theorem bounded {op : ℕ × ℕ → ℕ}
    (raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (op p))
    (bound : ∀ i j, op (i, j) ≤ i) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => op (a x, b x) := by
  obtain ⟨F, hF, e⟩ := raw
  have h : IsPolyTime (fun x => bitEncode (a x, b x)) := polyPack ha.binary hb.binary
  have ht := length (((polyPack (h.comp hF) ha).comp isPolyTime_clampedUnary).comp polyTail)
  simpa only [Function.comp_def, e, clampedUnary, undelimit_delimit,
    BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat, List.length_replicate, min_eq_left (bound _ _),
    List.length_tail, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_sub_cancel] using ht

/-- Truncated subtraction of polynomial-time unary counts, via
`BinaryNatArith.natSub_raw` and `isPolyTime_clampedUnary`. -/
theorem sub (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun x => a x - b x :=
  bounded (op := fun p => p.1 - p.2) natSub_raw Nat.sub_le ha hb

/-- Floor division of polynomial-time unary counts (zero for divisor zero), via
`BinaryNatArith.natDiv_raw` and `isPolyTime_clampedUnary`. -/
theorem div (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun x => a x / b x :=
  bounded (op := fun p => p.1 / p.2) natDiv_raw Nat.div_le_self ha hb

/-- Remainder of polynomial-time unary counts (the dividend for divisor zero), via
`BinaryNatArith.natMod_raw` and `isPolyTime_clampedUnary`. -/
theorem mod (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun x => a x % b x :=
  bounded (op := fun p => p.1 % p.2) natMod_raw Nat.mod_le ha hb

end Cslib.Complexity.PolynomialEncoding.PolyCount
