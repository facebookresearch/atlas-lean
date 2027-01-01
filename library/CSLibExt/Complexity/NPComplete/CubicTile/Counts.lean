/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Unary addresses for the grid encoder

Coordinates of a vertex can be recovered by division and remainder on
polynomial-time unary counts. Division by zero gives zero. Mask bits are
addressed in the raw payload by dropping a unary prefix.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.PolyCount

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open FrameLoop StreamScan

variable {a b : List Bool → ℕ} {f : List Bool → List Bool}

/-- Precompose a polynomial-time unary count with a polynomial-time bitstring
function, by `IsPolyTime.comp`. -/
theorem precomp (ha : PolyCount a) (hf : IsPolyTime f) : PolyCount (fun x => a (f x)) :=
  hf.comp ha

/-- Drop the specified polynomial-time unary count of bits from a
polynomial-time bitstring by `PolyTime.dropU` and `PolyTime.comp2`. -/
theorem drop (ha : PolyCount a) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).drop (a x)) := by
  unfold PolyCount at ha
  simpa only [List.length_replicate] using PolyTime.comp2 ha hf PolyTime.dropU

/-- Read a bit of a polynomial-time bitstring at a polynomial-time unary address, defaulting
to false, by `polyHead` on the dropped suffix. -/
theorem bit (ha : PolyCount a) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).getD (a x) false) := by
  simpa only [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD] using
    polyHead (ha.drop hf)

/-- Truncated subtraction of polynomial-time unary counts by dropping bits
and using `List.drop_replicate`. -/
theorem sub (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x - b x) := by
  unfold PolyCount at ha ⊢
  simpa only [List.drop_replicate] using hb.drop ha

/-- Choose between two polynomial-time unary counts using a polynomial-time
Boolean test and `PolyTime.ite`. -/
theorem ite {g : List Bool → Bool} (hg : IsPolyTime g) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if g x then a x else b x) := by
  unfold PolyCount at ha hb ⊢
  convert PolyTime.ite hg ha hb using 2 with x
  dsimp only
  split <;> rfl

private theorem quotient_bits (n d : ℕ) :
    List.replicate (n / d) false = (List.range n).flatMap
      (fun i => if 1 ≤ d ∧ (i + 1) * d ≤ n then [false] else []) := by
  have hs (k : ℕ) :
      (List.range k).flatMap (fun i => if 1 ≤ d ∧ (i + 1) * d ≤ n then [false] else []) =
        List.replicate (min k (n / d)) false := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      by_cases hd : 0 < d
      · simp only [and_iff_right (show 1 ≤ d from hd), ← Nat.le_div_iff_mul_le hd]
        split
        · rw [min_eq_left (by omega), min_eq_left (by omega), List.replicate_succ']
        · rw [min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
      · have : d = 0 := by omega
        simp [this]
  rw [hs, min_eq_right (Nat.div_le_self ..)]

/-- Floor division of polynomial-time unary counts, including a zero divisor.
Use `polyFlatMapRange` to emit one bit for each positive multiple of the divisor
bounded by the dividend. -/
theorem div (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x / b x) := by
  unfold PolyCount
  simp only [quotient_bits]
  apply polyFlatMapRange ha
  have hn := ha.precomp polyAfterFrame
  have hd := hb.precomp polyAfterFrame
  have hi := (PolyCount.length polyFirstFrame).add (PolyCount.const 1)
  have hg := IsPolyTime.combine Bool.and ((PolyCount.const 1).le hd) ((hi.mul hd).le hn)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using
    polyIte hg (polyConst [false]) (polyConst [])

/-- Remainder of polynomial-time unary counts by `Nat.mod_eq_sub_mul_div`. -/
theorem mod (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x % b x) := by
  simpa only [Nat.mod_eq_sub_mul_div] using ha.sub (hb.mul (ha.div hb))

end Cslib.Complexity.PolynomialEncoding.PolyCount
