/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Jet
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Translations, shifts, and triangle symmetries

The shift acts on the two-coordinate translation group. Include a separate
triangle symmetry so that squares and cubes of commutators land in commuting
factors. Commuting a power with a translation recovers the sum used in the
shift identity.
-/

@[expose] public noncomputable section

namespace GroupLawSeparation

attribute [local instance] commutatorElement

/-- Coordinates in the product of the affine group of translations and integer
shifts with the symmetry group of the triangle. -/
@[ext] structure Q where
  /-- Translation. -/
  a : A
  /-- Shift index. -/
  d : ℤ
  /-- Triangle symmetry. -/
  s : DihedralGroup 3

/-- Affine composition in the first two coordinates and ordinary composition
in the symmetry coordinate. -/
instance instGroupQ : Group Q where
  mul i j := ⟨i.a + shift i.d j.a, i.d + j.d, i.s * j.s⟩
  one := ⟨0, 0, 1⟩
  inv i := ⟨shift (-i.d) i.a, -i.d, i.s⁻¹⟩
  mul_assoc i j k := by
    apply Q.ext
    · change i.a + shift i.d j.a + shift (i.d + j.d) k.a =
        i.a + shift i.d (j.a + shift j.d k.a)
      rw [shift_add, shift_shift, add_assoc]
    · exact add_assoc _ _ _
    · exact mul_assoc _ _ _
  one_mul i := by
    change Q.mk (0 + shift 0 i.a) (0 + i.d) (1 * i.s) = i
    simp
  mul_one i := by
    change Q.mk (i.a + shift i.d 0) (i.d + 0) (i.s * 1) = i
    simp
  inv_mul_cancel i := by
    change Q.mk (shift (-i.d) i.a + shift (-i.d) i.a) (-i.d + i.d) (i.s⁻¹ * i.s) =
      Q.mk 0 0 1
    rw [add_twice, neg_add_cancel, inv_mul_cancel]

/-- The pure translation by the given pair. -/
def translate (a : A) : Q := ⟨a, 0, 1⟩

/-- The triangle symmetry of a product is the product of the two symmetries. -/
@[simp] theorem Q.mul_s (i j : Q) : (i * j).s = i.s * j.s := rfl

/-- The identity has trivial triangle symmetry. -/
@[simp] theorem Q.one_s : (1 : Q).s = 1 := rfl

/-- The triangle symmetry of an inverse is the inverse symmetry. -/
@[simp] theorem Q.inv_s (i : Q) : (i⁻¹).s = i.s⁻¹ := rfl

/-- A pure translation has trivial triangle symmetry. -/
@[simp] theorem translate_s (a : A) : (translate a).s = 1 := rfl

/-- The observation of the sum of two translation coordinates is unchanged by
a common left multiplication. -/
theorem observe_left (b : ℕ → F) (k i j : Q) :
    observe b ((k * i).a + (k * j).a) = observe b (i.a + j.a) := by
  change observe b (k.a + shift k.d i.a + (k.a + shift k.d j.a)) = _
  rw [add_add_add_comm, add_twice, zero_add, ← shift_add, observe_shift]

/-- Prepending a translation adds its pair to the translation coordinate. -/
theorem translate_mul_a (a : A) (i : Q) : (translate a * i).a = a + i.a := by
  change a + shift 0 i.a = _
  rw [shift_zero]

private theorem comm_d (i j : Q) : ⁅i, j⁆.d = 0 := by
  change i.d + j.d + -i.d + -j.d = 0
  omega

private theorem triangle_cube (x y : DihedralGroup 3) : ⁅x, y⁆ ^ 3 = 1 := by
  cases x <;> cases y <;> simp [commutatorElement_def, show (3 : ZMod 3) = 0 by decide]

private theorem comm_sq (i j : Q) :
    ⁅i, j⁆ ^ 2 = Q.mk 0 0 (⁅i, j⁆.s ^ 2) := by
  rw [sq, sq]
  change Q.mk (⁅i, j⁆.a + shift ⁅i, j⁆.d ⁅i, j⁆.a) (⁅i, j⁆.d + ⁅i, j⁆.d) _ = _
  rw [comm_d, shift_zero, add_twice, zero_add]

/-- Cubing a commutator leaves precisely its translation. -/
theorem comm_cube (i j : Q) : ⁅i, j⁆ ^ 3 = translate ⁅i, j⁆.a := by
  rw [pow_succ, comm_sq]
  apply Q.ext
  · change 0 + shift 0 ⁅i, j⁆.a = ⁅i, j⁆.a
    rw [shift_zero, zero_add]
  · change 0 + ⁅i, j⁆.d = 0
    rw [comm_d, zero_add]
  · change ⁅i, j⁆.s ^ 2 * ⁅i, j⁆.s = 1
    rw [← pow_succ]
    simpa only [commutatorElement_def, Q.mul_s, Q.inv_s] using triangle_cube i.s j.s

/-- A commutator squared commutes with every commutator cubed in the projection group. -/
theorem comm_powers (i j k l : Q) : ⁅⁅i, j⁆ ^ 2, ⁅k, l⁆ ^ 3⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm, comm_sq, comm_cube]
  generalize ⁅i, j⁆.s ^ 2 = s
  generalize ⁅k, l⁆.a = a
  change Q.mk (0 + shift 0 a) 0 (s * 1) = Q.mk (a + shift 0 0) 0 (1 * s)
  simp

private theorem pow_d (i : Q) (n : ℕ) : (i ^ n).d = n * i.d := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, ← ih]
    rfl

/-- The commutator of a natural power and a translation is a translation.
Its pair is the original pair plus its shift by the exponent times the
shift index of the element raised to that power. -/
theorem comm_translate (i : Q) (m : ℕ) (a : A) :
    ⁅i ^ m, translate a⁆ = translate (H (m * i.d) a) := by
  rw [← pow_d, commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  generalize i ^ m = q
  apply Q.ext
  · change q.a + shift q.d a = H q.d a + shift 0 a + shift (0 + 0) q.a
    rw [H, zero_add, shift_zero, shift_zero, add_comm a, add_assoc (shift q.d a) a a,
      add_twice, add_zero,
      add_comm]
  · change q.d + 0 = 0 + 0 + q.d
    simp
  · simp

end GroupLawSeparation
