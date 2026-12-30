/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination

/-!
# Odd multipliers on binary Laurent polynomials

Equating two polynomials after multiplication by factors of augmentation one
defines a relation stable under a shift recurrence. Folding exponents modulo
powers of two detects a necessary condition for this relation.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.QuasivarietyTests

open LaurentPolynomial

/-- The coefficient field of the lamps. -/
abbrev K := ZMod 2

/-- A finite configuration of binary lamps indexed by the integers. -/
abbrev Lamp := LaurentPolynomial K

/-- Binary lamps on residues modulo `n`. -/
abbrev Cycle (n : ℕ) := AddMonoidAlgebra K (ZMod n)

/-- The lamp ring has characteristic two by `charP_of_injective_ringHom`
applied to the coefficient embedding. -/
theorem lampChar : CharP Lamp 2 :=
  charP_of_injective_ringHom (algebraMap K Lamp).injective 2

/-- For each period the folded ring has characteristic two by
`charP_of_injective_ringHom` applied to the coefficient embedding. -/
theorem cycleChar (n : ℕ) : CharP (Cycle n) 2 :=
  charP_of_injective_ringHom (algebraMap K (Cycle n)).injective 2

attribute [local instance] lampChar cycleChar

/-- Reduce exponents modulo `n`, adding coefficients that land at the same residue. -/
def fold (n : ℕ) : Lamp →+* Cycle n :=
  AddMonoidAlgebra.mapDomainRingHom K (Int.castRingHom (ZMod n)).toAddMonoidHom

/-- A monomial folds to a single lamp at its residue by
`AddMonoidAlgebra.mapDomain_single`. -/
theorem fold_T (n : ℕ) (d : ℤ) :
    fold n (T d) = AddMonoidAlgebra.single (d : ZMod n) 1 :=
  AddMonoidAlgebra.mapDomain_single

/-- Folding a shift gives the identity exactly for multiples of the period. -/
theorem fold_T_eq_one (n : ℕ) (d : ℤ) : fold n (T d) = 1 ↔ (n : ℤ) ∣ d := by
  rw [fold_T, AddMonoidAlgebra.one_def,
    (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := K))).eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The sum of the coefficients, obtained by setting the Laurent variable to one. -/
def aug : Lamp →+* K := eval₂ (RingHom.id K) 1

/-- Each shift has augmentation one by `LaurentPolynomial.eval₂_T`. -/
private theorem aug_T (d : ℤ) : aug (T d) = 1 := by simp [aug, eval₂_T]

/-- Every lamp of augmentation one folds to a unit modulo `2^k`,
by the Frobenius identity `add_pow_char_pow`. -/
theorem fold_unit (k : ℕ) {x : Lamp} (hx : aug x = 1) : IsUnit (fold (2^k) x) := by
  have frob (y : Lamp) :
      fold (2^k) y ^ (2^k) = algebraMap K (Cycle (2^k)) (aug y) := by
    induction y using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, add_pow_char_pow, ha, hb, map_add, map_add]
    | C_mul_T d r =>
      rcases (show ∀ t : K, t = 0 ∨ t = 1 by decide) r with rfl | rfl
      · simp
      · rw [map_one, one_mul, aug_T, map_one, fold_T, AddMonoidAlgebra.single_pow,
          nsmul_eq_mul, ZMod.natCast_self, zero_mul, one_pow, AddMonoidAlgebra.one_def]
  rw [← isUnit_pow_iff (show (2:ℕ)^k ≠ 0 by positivity), frob, hx, map_one]
  exact isUnit_one

/-- Two configurations match if they become equal after multiplication by
possibly different factors of augmentation one. -/
def Match (a b : Lamp) : Prop :=
  ∃ l m : Lamp, aug l = 1 ∧ aug m = 1 ∧ a * l = b * m

private theorem match_refl (a : Lamp) : Match a a := ⟨1, 1, map_one _, map_one _, rfl⟩

private theorem match_symm {a b : Lamp} (h : Match a b) : Match b a := by
  obtain ⟨l, m, hl, hm, e⟩ := h
  exact ⟨m, l, hm, hl, e.symm⟩

private theorem match_trans {a b c : Lamp} (h : Match a b) (g : Match b c) : Match a c := by
  obtain ⟨l, m, hl, hm, e⟩ := h
  obtain ⟨r, s, hr, hs, f⟩ := g
  exact ⟨l*r, s*m, by simp [hl, hr], by simp [hs, hm],
    by rw [← mul_assoc, e, mul_right_comm, f, mul_assoc]⟩

/-- The displacement of `a` under the shift by `d` in characteristic two. -/
def diff (d : ℤ) (a : Lamp) := (1 + T d) * a

/-- Matching displacements for `d,e` imply matching displacements for `d,e+2d`. -/
theorem Match.step {a : Lamp} {d e : ℤ} (h : Match (diff d a) (diff e a)) :
    Match (diff d a) (diff (e + 2*d) a) := by
  obtain ⟨l, m, hl, hm, eq⟩ := h
  refine ⟨l + T e * (1 + T d) * m, m, ?_, hm, ?_⟩
  · simp [hl, aug_T, CharTwo.add_self_eq_zero]
  · have h₂ : (2 : Lamp) = 0 := by simpa using CharP.cast_eq_zero Lamp 2
    rw [mul_add, eq]
    unfold diff
    rw [T_add, two_mul, T_add]
    linear_combination (a * m * T e * (1 + T d)) * h₂

/-- For a nonzero lamp, matching displacements imply identical divisibility
of the two shifts by each power of two. -/
theorem Match.dvd_iff {a : Lamp} {d e : ℤ} (h : Match (diff d a) (diff e a))
    (ha : a ≠ 0) (k : ℕ) : (2 : ℤ)^k ∣ d ↔ (2 : ℤ)^k ∣ e := by
  obtain ⟨l, m, hl, hm, eq⟩ := h
  unfold diff at eq
  rw [mul_right_comm, mul_right_comm (1 + T e)] at eq
  have hf := congrArg (fold (2^k)) (mul_right_cancel₀ ha eq)
  simp only [map_mul, map_add, map_one] at hf
  have z (x : Cycle (2^k)) : 1 + x = 0 ↔ x = 1 := by
    rw [add_eq_zero_iff_neg_eq, CharTwo.neg_eq, eq_comm]
  rw [← show ((2^k : ℕ) : ℤ) = 2^k by simp, ← fold_T_eq_one, ← fold_T_eq_one,
    ← z, ← z, ← (fold_unit k hl).mul_left_eq_zero, hf, (fold_unit k hm).mul_left_eq_zero]

/-- A scalar test on lamps that vanishes at zero and ignores shifts. -/
structure Test where
  /-- The scalar assigned to a lamp. -/
  val : Lamp → K
  /-- The empty configuration has scalar zero. -/
  zero : val 0 = 0
  /-- Shifting the indices leaves the test unchanged. -/
  shift (d : ℤ) (x : Lamp) : val (T d * x) = val x

open scoped Classical in
/-- Test for matching a specified nonzero configuration. -/
def classTest (r : {x : Lamp // x ≠ 0}) : Test where
  val x := if Match x r then 1 else 0
  zero := by
    have h : ¬ Match 0 r := by
      rintro ⟨l, m, _, hm, e⟩
      have : m ≠ 0 := by rintro rfl; simp at hm
      exact mul_ne_zero r.property this (e.symm.trans (zero_mul _))
    simp [h]
  shift d x := by
    have h : Match (T d * x) x :=
      ⟨1, T d, map_one _, aug_T d, by rw [mul_one, mul_comm]⟩
    simp only [show Match (T d * x) r ↔ Match x r from
      ⟨match_trans (match_symm h), match_trans h⟩]

/-- The tests indexed by nonzero configurations jointly detect matching,
including the case where both inputs are zero. -/
theorem classTest_eq_iff (x y : Lamp) :
    (∀ r, (classTest r).val x = (classTest r).val y) ↔ Match x y := by
  classical
  constructor
  · intro h
    by_cases hy : y = 0
    · by_cases hx : x = 0
      · rw [hx, hy]; exact match_refl _
      · apply match_symm
        simpa [classTest, match_refl] using (h ⟨x, hx⟩).symm
    · simpa [classTest, match_refl] using h ⟨y, hy⟩
  · intro h r
    simp only [classTest, show Match x r ↔ Match y r from
      ⟨match_trans (match_symm h), match_trans h⟩]

open scoped Classical in
/-- Test whether the configuration remains nonzero after folding modulo `p`. -/
def cycleTest (p : ℕ) : Test where
  val x := if fold p x = 0 then 0 else 1
  zero := by simp
  shift d x := by
    simp only [map_mul, ((isUnit_T d).map (fold p)).mul_right_eq_zero]

end MathlibExt.GroupTheory.QuasivarietyTests
