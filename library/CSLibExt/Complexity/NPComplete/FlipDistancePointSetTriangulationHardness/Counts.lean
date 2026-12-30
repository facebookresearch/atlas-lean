/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Code

/-!
# Unary counters and Boolean tests on the loop inputs

Truncated subtraction is iteration of the tail operation. The same iteration addresses
individual bits in the Karp word. All other arithmetic here uses `PolyCount` directly.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop

variable {X : Type} {c f g : X → Word} {n m : X → ℕ} {p q : X → Prop}

/-- Read a constant counter by `PolyCount.const`. -/
theorem num (c : X → Word) (k : ℕ) : Counts c (fun _ => k) := ⟨_,PolyCount.const k,fun _ => rfl⟩

/-- Add two available counts by `PolyCount.add`. -/
theorem Counts.add (a : Counts c n) (b : Counts c m) : Counts c (fun x => n x + m x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,hf.add hg,fun x => by simp only [ef,eg]⟩

/-- Multiply two available counts by `PolyCount.mul`. -/
theorem Counts.mul (a : Counts c n) (b : Counts c m) : Counts c (fun x => n x * m x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,hf.mul hg,fun x => by simp only [ef,eg]⟩

/-- Raise an available count to any fixed natural exponent. -/
theorem Counts.pow (a : Counts c n) (k : ℕ) : Counts c (fun x => n x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using num c 1
  | succ k ih => simpa only [pow_succ] using ih.mul a

/-- Test the order of available counts by `PolyCount.le`. -/
theorem Counts.le (a : Counts c n) (b : Counts c m) : Checks c (fun x => n x ≤ m x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,hf.le hg,fun x => by simp only [ef,eg,decide_eq_true_eq]⟩

/-- Test equality of available counts by `PolyCount.eq`. -/
theorem Counts.eq (a : Counts c n) (b : Counts c m) : Checks c (fun x => n x = m x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,hf.eq hg,fun x => by simp only [ef,eg,decide_eq_true_eq]⟩

/-- Drop a counted prefix by `polyCountIterate` applied to `polyTail`. -/
theorem Writes.drop (a : Writes c f) (b : Counts c n) :
    Writes c (fun x => (f x).drop (n x)) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,polyCountIterate polyTail (by intro x; simp) hg hf,
    fun x => by simp only [List.tail_iterate,ef,eg]⟩

/-- Read a bit, taking false outside the given word. -/
theorem Writes.bit (a : Writes c f) (b : Counts c n) :
    Checks c (fun x => (f x).getD (n x) false = true) := by
  obtain ⟨_,h,e⟩ := a.drop b
  exact ⟨_,polyHead h,fun x => by
    simp only [e,List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD]⟩

/-- Subtract available counters with truncation at zero. -/
theorem Counts.sub (a : Counts c n) (b : Counts c m) : Counts c (fun x => n x - m x) :=
  (a.unary.drop b).length.congr fun _ => by rw [List.length_drop,List.length_replicate]

/-- Test the negation by `polyNotB`. -/
theorem Checks.neg (a : Checks c p) : Checks c (fun x => ¬ p x) := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨_,polyNotB h,fun x => by simp [← e]⟩

/-- Test a conjunction by `IsPolyTime.combine`. -/
theorem Checks.both (a : Checks c p) (b : Checks c q) : Checks c (fun x => p x ∧ q x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,IsPolyTime.combine (· && ·) hf hg,fun x => by simp only [Bool.and_eq_true,ef,eg]⟩

/-- Test a disjunction by `IsPolyTime.combine`. -/
theorem Checks.either (a : Checks c p) (b : Checks c q) : Checks c (fun x => p x ∨ q x) := by
  obtain ⟨_,hf,ef⟩ := a
  obtain ⟨_,hg,eg⟩ := b
  exact ⟨_,IsPolyTime.combine (· || ·) hf hg,fun x => by simp only [Bool.or_eq_true,ef,eg]⟩

/-- Test a material implication. -/
theorem Checks.imp (a : Checks c p) (b : Checks c q) : Checks c (fun x => p x → q x) :=
  (a.neg.either b).congr fun _ => imp_iff_not_or.symm

/-- Test strict order by negating the reverse weak order. -/
theorem Counts.lt (a : Counts c n) (b : Counts c m) : Checks c (fun x => n x < m x) :=
  (b.le a).neg.congr fun _ => not_le

/-- Select between two word computations with `polyIte`. -/
theorem Checks.word (a : Checks c p) [DecidablePred p] (b : Writes c f) (d : Writes c g) :
    Writes c (fun x => if p x then f x else g x) := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,hf,ef⟩ := b
  obtain ⟨_,hg,eg⟩ := d
  exact ⟨_,polyIte h hf hg,fun x => by simp only [e,ef,eg]⟩

/-- Select between two unary counters. -/
theorem Checks.count (a : Checks c p) [DecidablePred p] (b : Counts c n) (d : Counts c m) :
    Counts c (fun x => if p x then n x else m x) :=
  (a.word b.unary d.unary).length.congr fun _ => by split <;> simp

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
