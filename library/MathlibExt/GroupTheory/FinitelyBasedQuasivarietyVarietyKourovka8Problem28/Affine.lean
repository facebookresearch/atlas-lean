/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.OddMultipliers
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Group.Commutator

/-!
# The common projection of the test groups

An integer shift and a lamp translation act on the indices of a binary vector.
In the resulting semidirect product, changing generator shifts by multiples
of `3p` preserves both the vector labels modulo three and the lamp modulo `p`
for every word.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.QuasivarietyTests

open LaurentPolynomial
open scoped commutatorElement

attribute [local instance] lampChar cycleChar

/-- An affine transformation of lamps, acting by `i ↦ c + T d * i`. -/
@[ext] structure Motion where
  /-- The translation. -/
  c : Lamp
  /-- The shift. -/
  d : ℤ

namespace Motion

/-- Compose affine motions by shifting the second translation by the first shift, adding the first
translation, and adding the shifts. -/
instance instMul : Mul Motion where
  mul g h := ⟨g.c + T g.d * h.c, g.d + h.d⟩
/-- The affine motion with zero translation and zero shift. -/
instance instOne : One Motion where
  one := ⟨0, 0⟩
/-- Reverse the shift and multiply the translation by `T (-g.d)` in characteristic two. -/
instance instInv : Inv Motion where
  inv g := ⟨T (-g.d) * g.c, -g.d⟩

/-- The translation of `g * h` is `g.c + T g.d * h.c`. -/
@[simp] theorem mul_c (g h : Motion) : (g*h).c = g.c + T g.d * h.c := rfl
/-- The shift of a product of motions is the sum of their shifts. -/
@[simp] theorem mul_d (g h : Motion) : (g*h).d = g.d + h.d := rfl
/-- The translation of the inverse motion is `T (-g.d) * g.c`. -/
@[simp] theorem inv_c (g : Motion) : g⁻¹.c = T (-g.d) * g.c := rfl
/-- The shift of the inverse motion is the negative of the original shift. -/
@[simp] theorem inv_d (g : Motion) : g⁻¹.d = -g.d := rfl
/-- The identity motion has zero translation. -/
@[simp] theorem one_c : (1 : Motion).c = 0 := rfl
/-- The identity motion has zero shift. -/
@[simp] theorem one_d : (1 : Motion).d = 0 := rfl

/-- Composition of the affine transformations. -/
instance instGroup : Group Motion where
  mul_assoc g h k := by
    simp only [Motion.ext_iff, mul_c, mul_d, T_add, mul_add, mul_assoc, add_assoc, and_self]
  one_mul g := by simp [Motion.ext_iff]
  mul_one g := by simp [Motion.ext_iff]
  inv_mul_cancel g := by simp [Motion.ext_iff, CharTwo.add_self_eq_zero]

/-- The affine image of a lamp. -/
def act (g : Motion) (i : Lamp) := g.c + T g.d * i

/-- A vector has finite support on the set of all lamp configurations. -/
abbrev Vec := Lamp →₀ K

/-- The permutation action of an affine transformation on basis vectors. -/
def move (g : Motion) : Vec →ₗ[K] Vec := Finsupp.lmapDomain K K g.act

/-- The identity motion fixes every finitely supported vector on lamp configurations. -/
@[simp] theorem move_one (v : Vec) : move 1 v = v := by
  have e : act 1 = id := funext fun i => by simp [act]
  simp [move, e]

/-- The product `g * h` acts on a vector by applying `h` first and then `g`. -/
theorem move_mul (g h : Motion) (v : Vec) : move (g*h) v = move g (move h v) := by
  have e : act (g*h) = g.act ∘ h.act := by
    ext1 i
    simp only [act, Function.comp_apply, mul_c, mul_d, T_add, mul_add, mul_assoc, add_assoc]
  exact (congrArg (fun f => Finsupp.mapDomain f v) e).trans Finsupp.mapDomain_comp

/-- Moving a singleton acts on its index and preserves its coefficient,
by `Finsupp.mapDomain_single`. -/
@[simp] theorem move_single (g : Motion) (i : Lamp) (r : K) :
    move g (Finsupp.single i r) = Finsupp.single (g.act i) r :=
  Finsupp.mapDomain_single

end Motion

open Motion

/-- A point of the common quotient, a vector with an affine transformation. -/
@[ext] structure Point where
  /-- Vector component. -/
  v : Vec
  /-- Affine component. -/
  g : Motion

namespace Point

/-- Multiply points by adding the first vector to the image of the second under the first motion
and composing the motions. -/
instance instMul : Mul Point where
  mul x y := ⟨x.v + x.g.move y.v, x.g * y.g⟩
/-- The point with zero vector and identity motion. -/
instance instOne : One Point where
  one := ⟨0, 1⟩
/-- Invert the motion and negate the image of the vector under the inverse motion. -/
instance instInv : Inv Point where
  inv x := ⟨-(x.g⁻¹.move x.v), x.g⁻¹⟩

/-- The vector of `x * y` is the sum of `x.v` and the image of `y.v` under `x.g`. -/
@[simp] theorem mul_v (x y : Point) : (x*y).v = x.v + x.g.move y.v := rfl
/-- The motion of `x * y` is the product `x.g * y.g`. -/
@[simp] theorem mul_g (x y : Point) : (x*y).g = x.g * y.g := rfl
/-- The vector of the inverse point is the negative of the vector moved by the inverse motion. -/
@[simp] theorem inv_v (x : Point) : x⁻¹.v = -(x.g⁻¹.move x.v) := rfl
/-- The motion of the inverse point is the inverse of the original motion. -/
@[simp] theorem inv_g (x : Point) : x⁻¹.g = x.g⁻¹ := rfl
/-- The identity point has zero vector. -/
@[simp] theorem one_v : (1 : Point).v = 0 := rfl
/-- The identity point has identity motion. -/
@[simp] theorem one_g : (1 : Point).g = 1 := rfl

/-- The semidirect product for the permutation action on vectors. -/
instance instGroup : Group Point where
  mul_assoc x y z := by simp [Point.ext_iff, move_mul, add_assoc, mul_assoc]
  one_mul x := by simp [Point.ext_iff]
  mul_one x := by simp [Point.ext_iff]
  inv_mul_cancel x := by simp [Point.ext_iff]

end Point

/-- Label parities, obtained by adding vector entries on each fiber of the fold modulo three. -/
def labels : Vec →ₗ[K] Cycle 3 →₀ K := Finsupp.lmapDomain K K (fold 3)

private theorem labels_move (g : Motion) (v : Vec) :
    labels (g.move v) = Finsupp.mapDomain
      (fun i => fold 3 g.c + fold 3 (T g.d) * i) (labels v) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  ext1 i
  simp [act, mul_comm]

/-- Words in countably many letters. -/
abbrev Word := FreeGroup ℕ

/-- An assignment to the common quotient extended to all words. -/
abbrev Assignment := Word →* Point

/-- Change just the generator shifts by `3p` times an arbitrary integer sequence. -/
def alter (ρ : Assignment) (p : ℕ) (y : ℕ → ℤ) : Assignment :=
  FreeGroup.lift fun i =>
    let x := ρ (FreeGroup.of i)
    ⟨x.v, x.g.c, x.g.d + (3 * (p : ℤ)) * y i⟩

private theorem alter_motion (ρ : Assignment) (p : ℕ) (y : ℕ → ℤ)
    (n : ℕ) (hn : (n : ℤ) ∣ 3 * p) (w : Word) :
    ((alter ρ p y w).g.d : ZMod n) = ((ρ w).g.d : ZMod n) ∧
      fold n (alter ρ p y w).g.c = fold n (ρ w).g.c := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    simp only [alter, FreeGroup.lift_apply_of, Int.cast_add, Int.cast_mul (3 * (p : ℤ)),
      hm, zero_mul, add_zero, and_self]
  | inv_of i ih =>
    simp only [map_inv, Point.inv_g, inv_c, inv_d, Int.cast_neg, map_mul, fold_T,
      ih.1, ih.2, and_self]
  | mul a b ha hb =>
    simp only [map_mul, Point.mul_g, mul_c, mul_d, Int.cast_add, map_add, fold_T,
      ha.1, ha.2, hb.1, hb.2, and_self]

/-- Folding the translation of any word modulo `p` ignores changes of
generator shifts by multiples of `3p`. -/
theorem alter_fold (ρ : Assignment) (p : ℕ) (y : ℕ → ℤ) (w : Word) :
    fold p (alter ρ p y w).g.c = fold p (ρ w).g.c :=
  (alter_motion ρ p y p (dvd_mul_left _ _) w).2

/-- The label parities of any word ignore changes of generator shifts by
multiples of `3p`. -/
theorem alter_labels (ρ : Assignment) (p : ℕ) (y : ℕ → ℤ) (w : Word) :
    labels (alter ρ p y w).v = labels (ρ w).v := by
  have hm := alter_motion ρ p y 3 (by simp)
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp [alter]
  | inv_of i ih =>
    simp only [map_inv, Point.inv_v, map_neg, labels_move, inv_c, inv_d,
      map_mul, fold_T, Int.cast_neg, (hm _).1, (hm _).2, ih]
  | mul a b ha hb =>
    simp only [map_mul, Point.mul_v, map_add, labels_move, (hm _).2, fold_T, (hm _).1, ha, hb]

/-- The integer sequence of the generator shifts. -/
def shifts (ρ : Assignment) (i : ℕ) : ℤ := (ρ (FreeGroup.of i)).g.d

/-- Altering the assignment by `y` adds `3p • y` to its sequence of shifts. -/
theorem shifts_alter (ρ : Assignment) (p : ℕ) (y : ℕ → ℤ) :
    shifts (alter ρ p y) = shifts ρ + (3 * (p : ℤ)) • y := by
  ext i
  simp [shifts, alter]

/-- The integer shift of a word as an additive function of the shifts of its letters. -/
def form (w : Word) : (ℕ → ℤ) →+ ℤ :=
  (FreeGroup.lift (fun i => Multiplicative.ofAdd
    (Pi.evalAddMonoidHom (fun _ : ℕ => ℤ) i : (ℕ → ℤ) →+ ℤ)) w).toAdd

/-- The shift after evaluating any word is given by its additive form. -/
theorem form_shifts (w : Word) (ρ : Assignment) : form w (shifts ρ) = (ρ w).g.d := by
  induction w using FreeGroup.induction_on with
  | one => simp [form]
  | of i => simp [form, shifts]
  | inv_of i ih => simpa [form] using congrArg Neg.neg ih
  | mul a b ha hb => simpa [form] using congrArg₂ (· + ·) ha hb

end MathlibExt.GroupTheory.QuasivarietyTests
