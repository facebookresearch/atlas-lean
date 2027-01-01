/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.MasksDouble
import Mathlib.Algebra.Group.End

/-!
# Recognizing a point of the 360-point chart

Seven fixed labels suffice to compute one reflection between two translates of
an unknown point. When the point also moves a particular line, this calculation
identifies it with the label zero, without an order bound on the generated group.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {t : G}

private def R (x y : G) := x * y * x⁻¹

private lemma moved {x y : G} : R x y = y ↔ Commute x y := by
  rw [R, mul_inv_eq_iff_eq_mul]; rfl

private lemma inj (x : G) : Function.Injective (R x) := (MulAut.conj x).injective

private lemma turn (x y z : G) : R x (R y z) = R (R x y) (R x z) := by
  simp [R, mul_assoc]

private lemma twice (s : Reduced G D) {g : G} (hg : g ∈ D) (z : G) : R g (R g z) = z := by
  change MulAut.conj g (MulAut.conj g z) = z
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hg, map_one]; rfl

private lemma transport {x y z u v : G} (r : R x y = z) (h : R x u = u)
    (e : R y u = v) : R x v = R z u := by rw [← e, turn, r, h]

private lemma fixImage {x y z u : G} (r : R x y = z) (h : R y u = u) :
    R z (R x u) = R x u := by rw [← r, ← turn, h]

/- The seven positive and three negative tests for recognition at zero. -/
@[expose] public def identifies (m : Nat) :=
  ([9, 46, 123, 147, 150, 243, 343] : List Nat).all (m.testBit ·) &&
    !m.testBit 88 && !m.testBit 291 && !m.testBit 265

private lemma table (h : Realized D p 360 doubleChart.op) (i j k : Nat)
    (check : i < 360 ∧ j < 360 ∧ doubleChart.op i j = k) : R (p i) (p j) = p k := by
  rw [← check.2.2]
  exact (h.2 i check.1 j check.2.1).2.2

private lemma relation (s : Reduced G D) (h : Realized D p 360 doubleChart.op)
    (fixed : ∀ i ∈ ([9, 46, 123, 147, 150, 243, 343] : List Nat), R (p i) t = t) :
    R (p 117) (R (p 291) t) = R (p 88) t := by
  have a := fixImage (table h 3 46 43 (by decide +kernel)) (fixed 46 (by decide))
  have b := fixImage (table h 3 150 117 (by decide +kernel)) (fixed 150 (by decide))
  have c := fixImage (table h 12 343 330 (by decide +kernel)) (fixed 343 (by decide))
  have d := transport (table h 9 12 3 (by decide +kernel)) (fixed 9 (by decide)) rfl
  have e := transport (table h 123 155 3 (by decide +kernel)) (fixed 123 (by decide)) rfl
  have f := transport (table h 147 155 88 (by decide +kernel)) (fixed 147 (by decide)) rfl
  have g := transport (table h 243 291 12 (by decide +kernel)) (fixed 243 (by decide)) rfl
  have x := transport (table h 43 9 36 (by decide +kernel)) a
    (show R (p 9) (R (p 3) t) = R (p 12) t by rw [← d, twice s (h.1 9)])
  have y := transport (table h 117 123 36 (by decide +kernel)) b
    (show R (p 123) (R (p 3) t) = R (p 155) t by rw [← e, twice s (h.1 123)])
  have z := transport (table h 330 243 43 (by decide +kernel)) c
    (show R (p 243) (R (p 12) t) = R (p 291) t by rw [← g, twice s (h.1 243)])
  have eq := z.trans (x.trans y.symm)
  have aux : R (p 291) t = R (p 330) (R (p 117) (R (p 155) t)) := by
    rw [← eq, twice s (h.1 330)]
  rw [aux, turn (p 117) (p 330), table h 117 330 147 (by decide +kernel), twice s (h.1 117), f]

/- A point with these ten specified incidences equals the original point of label zero. -/
public theorem identified (s : Reduced G D) (h : Realized D p 360 doubleChart.op)
    (ht : t ∈ D) {m : Nat} (pr : Profile p 360 m t) (test : identifies m = true) : t = p 0 := by
  simp only [identifies, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at test
  have eq := relation s h (t := t) (by
    intro i hi
    have lt : i < 360 := by
      revert hi; decide +revert
    exact moved.mpr ((pr _ lt).mpr (test.1.1.1 i hi)))
  have cross (i : Nat) (hi : i < 360) (n : m.testBit i = false) : R (p i) t = R t (p i) :=
    s.cross _ (h.1 i) _ ht (fun c => by simpa [n] using (pr i hi).mp c)
  rw [cross 291 (by decide) test.1.2, cross 88 (by decide) test.1.1.2] at eq
  have n : ¬ Commute (p 88) (p 291) := by
    rw [(h.2 88 (by decide) 291 (by decide)).2.1]; decide +kernel
  have ne : R t (p 88) ≠ R t (p 291) := fun e => n (by rw [inj t e])
  have m₁ : ¬ Commute (p 117) (R t (p 291)) := fun c => ne (eq.symm.trans (moved.mpr c))
  have m₂ : R (p 265) (p 291) = p 88 := table h 265 291 88 (by decide +kernel)
  have m₃ : ¬ Commute (R t (p 265)) (R t (p 291)) := by
    rw [← moved, ← turn, m₂]; exact ne
  have e₀ : R t (p 265) = p 117 := by
    apply inj (R t (p 291))
    have b₁ : R t (p 291) ∈ D := s.stable _ _ (h.1 291)
    have b₂ : R t (p 265) ∈ D := s.stable _ _ (h.1 265)
    have q₁ : R (p 117) (R t (p 291)) = R (R t (p 291)) (p 117) := s.cross _ (h.1 _) _ b₁ m₁
    have q₂ : R (R t (p 265)) (R t (p 291)) = R (R t (p 291)) (R t (p 265)) :=
      s.cross _ b₂ _ b₁ m₃
    rw [← q₁, ← q₂, eq, ← turn, m₂]
  apply inj (p 265)
  rw [cross 265 (by decide) test.2, e₀, table h 265 0 117 (by decide +kernel)]

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
