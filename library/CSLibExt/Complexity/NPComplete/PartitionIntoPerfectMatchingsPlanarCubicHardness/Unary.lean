/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Unary indices for the planar cubic reduction

Work with the range iterator's unary convention. A bounded search can either produce
a bit for each witness or emit an index in unary for the unique witness. The latter
also computes the quotient of two indices, with the usual zero-divisor convention.
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

open Classical in
/-- Polynomial-time decidability on raw bit strings. -/
def Test (p : List Bool → Prop) : Prop := IsPolyTime fun w => decide (p w)

variable {p q : List Bool → Prop} {a b : List Bool → ℕ}

/-- Transport a polynomial-time decision along a pointwise equivalence. -/
theorem Test.congr (hp : Test p) (h : ∀ w, p w ↔ q w) : Test q :=
  (funext fun w => propext (h w) : p = q) ▸ hp

/-- A polynomial-time decision for any given procedure deciding `p` on strings
can serve as a test by `PolyTime.of_eq`. -/
theorem testBy [DecidablePred p] (hp : IsPolyTime fun w => decide (p w)) : Test p := by
  unfold Test
  exact PolyTime.of_eq hp (fun _ => by simp)

/-- Negate a polynomial-time test using `polyNotB`. -/
theorem Test.neg (hp : Test p) : Test fun w => ¬p w := by
  unfold Test at *
  convert polyNotB hp using 2 with w
  simp

/-- Conjoin two polynomial-time tests using `PolyTime.band` and `PolyTime.comp2`. -/
theorem Test.both (hp : Test p) (hq : Test q) : Test fun w => p w ∧ q w := by
  unfold Test at *
  convert PolyTime.comp2 hp hq PolyTime.band using 2 with w
  apply Bool.eq_iff_iff.mpr
  simp

/-- Disjoin two polynomial-time tests using `PolyTime.bor` and `PolyTime.comp2`. -/
theorem Test.either (hp : Test p) (hq : Test q) : Test fun w => p w ∨ q w := by
  unfold Test at *
  convert PolyTime.comp2 hp hq PolyTime.bor using 2 with w
  apply Bool.eq_iff_iff.mpr
  simp

/-- Strict comparison of polynomial-time unary counts by negating `PolyCount.le`. -/
theorem less (ha : PolyCount a) (hb : PolyCount b) : Test fun w => a w < b w :=
  (testBy (hb.le ha)).neg.congr fun _ => not_le

/-- Select between two polynomial-time strings by a decidable polynomial-time test
using `PolyTime.ite`. -/
theorem Test.word [DecidablePred p] (hp : Test p) {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun w => if p w then f w else g w := by
  unfold Test at hp
  convert PolyTime.ite hp hf hg using 2 with w
  simp

/-- Select between polynomial-time unary counts by a decidable polynomial-time test
using `Test.word` and thus `PolyTime.ite`. -/
theorem Test.count [DecidablePred p] (hp : Test p) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun w => if p w then a w else b w := by
  unfold PolyCount at *
  convert hp.word ha hb using 2 with w
  by_cases h : p w <;> simp [h]

/-- Evaluate a polynomial-time unary count on the part after the first frame by `polyAfterFrame`. -/
theorem shift (ha : PolyCount a) : PolyCount fun w => a (afterFrame w) :=
  polyAfterFrame.comp ha

/-- Given a polynomial-time unary bound `a` and a polynomial-time test of `r` on
the suffix and first frame length of every string, test for a witness below `a` in
polynomial time using `polyFlatMapRange`. -/
theorem bounded {r : List Bool → ℕ → Prop} (ha : PolyCount a)
    (hr : Test fun s => r (afterFrame s) (firstFrame s).length) :
    Test fun w => ∃ i < a w, r w i := by
  classical
  let f (w : List Bool) (i : ℕ) := if r w i then [true] else []
  have h := polyFlatMapRange (f := f) ha (hr.word (polyConst [true]) (polyConst []))
  have empty : Test fun w => ((List.range (a w)).flatMap (f w)).isEmpty = true := by
    unfold Test
    convert h.comp polyIsEmpty using 2 with w
    apply Bool.eq_iff_iff.mpr
    simp
  apply empty.neg.congr
  intro w
  simp [List.isEmpty_iff, List.flatMap_eq_nil_iff, f]

private theorem single (k n : ℕ) (h : k < n) :
    (List.range n).flatMap (fun i => if k = i then List.replicate i false else []) =
      List.replicate k false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases e : k = n
    · rw [ite_eq_left e, List.flatMap_eq_nil_iff.mpr, List.nil_append, e]
      intro i hi
      rw [List.mem_range] at hi
      exact ite_eq_right (by omega)
    rw [ite_eq_right e, List.append_nil, ih (by omega)]

/-- Compute `b` in unary via `polyFlatMapRange` when it lies strictly below the
polynomial-time unary bound `a`. The test comparing `b` on the suffix to the first
frame length must run in polynomial time on all strings. -/
theorem select (ha : PolyCount a) (h : ∀ w, b w < a w)
    (hb : Test fun s => b (afterFrame s) = (firstFrame s).length) : PolyCount b := by
  unfold PolyCount
  convert polyFlatMapRange (f := fun w i => if b w = i then List.replicate i false else []) ha
    (hb.word (show PolyCount fun s => (firstFrame s).length from .length polyFirstFrame)
      (polyConst [])) using 2 with w
  exact (single _ _ (h w)).symm

/-- Drop a polynomial-time unary number of bits from a polynomial-time string
by `PolyTime.dropU` and `PolyTime.comp2`. -/
theorem dropBits {f : List Bool → List Bool} (hf : IsPolyTime f) (ha : PolyCount a) :
    IsPolyTime fun w => (f w).drop (a w) := by
  unfold PolyCount at ha
  simpa using PolyTime.comp2 ha hf PolyTime.dropU

/-- Truncated subtraction of polynomial-time unary counts via `dropBits` and
`PolyCount.length`. -/
theorem sub (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun w => a w - b w := by
  unfold PolyCount at ha
  simpa using PolyCount.length (dropBits ha hb)

/-- Divide two polynomial-time unary counts (including a zero divisor) by testing
`Nat.div_eq_iff`. -/
theorem quotient (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun w => a w / b w := by
  apply select (ha.add (.const 1)) (fun w => Nat.lt_succ_of_le (Nat.div_le_self _ _))
  have hi := PolyCount.length polyFirstFrame
  have hz := testBy ((shift hb).eq (.const 0))
  have hm := hi.mul (shift hb)
  apply ((hz.both (testBy (hi.eq (.const 0)))).either (hz.neg.both
    ((testBy (hm.le (shift ha))).both
      (testBy ((shift ha).le (sub (hm.add (shift hb)) (.const 1))))))).congr
  intro w
  by_cases e : b (afterFrame w) = 0
  · simp [e, eq_comm]
  simp [e, Nat.div_eq_iff (Nat.pos_of_ne_zero e)]

/-- Remainder of polynomial-time unary counts by `Nat.mod_eq_sub_mul_div`. -/
theorem remainder (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun w => a w % b w := by
  simpa only [Nat.mod_eq_sub_mul_div] using sub ha (hb.mul (quotient ha hb))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine
