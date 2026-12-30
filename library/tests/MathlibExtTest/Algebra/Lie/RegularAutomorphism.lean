/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.RegularAutomorphism
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for Lie rings with a regular automorphism of finite order

The theorem is applied to Lie rings, to Lie algebras and to an automorphism of order one. The
concrete examples are Lie rings of vectors `(a, b, c)` with a regular automorphism of order four;
they are solvable but not nilpotent. The coefficients are the integers, and then the integers
modulo `3`, for which the theorem is applied with a multiple `n` of `3`, so that there is
`n`-torsion.
-/

@[expose] public section

namespace LieAlgebra.RegularAutomorphismTests

/-- A Lie ring with a regular automorphism `φ`, `φ ^ n = 1`, is solvable of derived length at most
`2 ^ n - 2`. -/
example {L : Type*} [LieRing L] (φ : L ≃ₗ⁅ℤ⁆ L) {n : ℕ} (hn : 0 < n) (hφ : φ^[n] = id)
    (hreg : ∀ x, φ x = x → x = 0) : IsSolvable L ∧ derivedLength ℤ L ≤ 2 ^ n - 2 :=
  have h := derivedSeries_eq_bot_of_regular_automorphism φ hn hφ hreg
  ⟨.mk h, Nat.sInf_le h⟩

/-- A Lie algebra over a commutative ring, in arbitrary universes. -/
example {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (φ : L ≃ₗ⁅R⁆ L) {n : ℕ}
    (hn : 0 < n) (hφ : φ^[n] = id) (hreg : ∀ x, φ x = x → x = 0) : IsSolvable L :=
  .mk (derivedSeries_eq_bot_of_regular_automorphism φ hn hφ hreg)

/-- For `n = 1` the bound is `0`: the identity is regular only on the zero Lie ring. -/
example {L : Type*} [LieRing L] (h : ∀ x : L, (LieEquiv.refl : L ≃ₗ⁅ℤ⁆ L) x = x → x = 0) :
    (⊤ : LieIdeal ℤ L) = ⊥ :=
  derivedSeries_eq_bot_of_regular_automorphism LieEquiv.refl one_pos rfl h

/-- Vectors `(a, b, c)` with entries in `A`. -/
def Vec (A : Type*) := Fin 3 → A

variable {A : Type*} [CommRing A]

instance instAddCommGroupVec : AddCommGroup (Vec A) := inferInstanceAs (AddCommGroup (Fin 3 → A))

/-- The bracket for which `(0, 0, 1)` fixes `(1, 0, 0)`, negates `(0, 1, 0)`, and these two
commute. -/
instance instLieRingVec : LieRing (Vec A) where
  bracket x y := ![x 2 * y 0 - y 2 * x 0, y 2 * x 1 - x 2 * y 1, 0]
  add_lie x y z := by
    funext i
    fin_cases i
    · change (x 2 + y 2) * z 0 - z 2 * (x 0 + y 0) = x 2 * z 0 - z 2 * x 0 + (y 2 * z 0 - z 2 * y 0)
      ring
    · change z 2 * (x 1 + y 1) - (x 2 + y 2) * z 1 = z 2 * x 1 - x 2 * z 1 + (z 2 * y 1 - y 2 * z 1)
      ring
    · exact (add_zero 0).symm
  lie_add x y z := by
    funext i
    fin_cases i
    · change x 2 * (y 0 + z 0) - (y 2 + z 2) * x 0 = x 2 * y 0 - y 2 * x 0 + (x 2 * z 0 - z 2 * x 0)
      ring
    · change (y 2 + z 2) * x 1 - x 2 * (y 1 + z 1) = y 2 * x 1 - x 2 * y 1 + (z 2 * x 1 - x 2 * z 1)
      ring
    · exact (add_zero 0).symm
  lie_self x := by
    funext i
    fin_cases i
    · exact sub_self (x 2 * x 0)
    · exact sub_self (x 2 * x 1)
    · rfl
  leibniz_lie x y z := by
    funext i
    fin_cases i
    · change x 2 * (y 2 * z 0 - z 2 * y 0) - 0 * x 0 =
        0 * z 0 - z 2 * (x 2 * y 0 - y 2 * x 0) + (y 2 * (x 2 * z 0 - z 2 * x 0) - 0 * y 0)
      ring
    · change 0 * x 1 - x 2 * (z 2 * y 1 - y 2 * z 1) =
        z 2 * (y 2 * x 1 - x 2 * y 1) - 0 * z 1 + (0 * y 1 - y 2 * (z 2 * x 1 - x 2 * z 1))
      ring
    · exact (add_zero 0).symm

/-- The endomorphism `(a, b, c) ↦ (-b, a, -c)`. -/
def rotationHom : Vec A →ₗ⁅ℤ⁆ Vec A where
  toFun x := ![-x 1, x 0, -x 2]
  map_add' x y := by
    funext i
    fin_cases i
    · exact neg_add (x 1) (y 1)
    · rfl
    · exact neg_add (x 2) (y 2)
  map_smul' c x := by
    funext i
    fin_cases i
    · exact (smul_neg c (x 1)).symm
    · rfl
    · exact (smul_neg c (x 2)).symm
  map_lie' {x y} := by
    funext i
    fin_cases i
    · change -(y 2 * x 1 - x 2 * y 1) = -x 2 * -y 1 - -y 2 * -x 1
      ring
    · change x 2 * y 0 - y 2 * x 0 = -y 2 * x 0 - -x 2 * y 0
      ring
    · exact neg_zero

lemma rotationHom_iterate_four : (rotationHom : Vec A →ₗ⁅ℤ⁆ Vec A)^[4] = id := by
  funext x i
  fin_cases i
  · exact neg_neg (x 0)
  · exact neg_neg (x 1)
  · exact (neg_neg (- -x 2)).trans (neg_neg (x 2))

/-- The automorphism `(a, b, c) ↦ (-b, a, -c)`, whose fourth power is the identity. -/
noncomputable def rotation : Vec A ≃ₗ⁅ℤ⁆ Vec A :=
  .ofBijective rotationHom (Function.bijective_iff_has_inverse.mpr
    ⟨rotationHom^[3], congrFun rotationHom_iterate_four, congrFun rotationHom_iterate_four⟩)

/-- The automorphism is regular when `A` has no `2`-torsion. -/
lemma eq_zero_of_rotation_eq (h : ∀ a : A, a + a = 0 → a = 0) (x : Vec A) (hx : rotation x = x) :
    x = 0 := by
  have h0 : -x 1 = x 0 := congrFun hx 0
  have h1 : x 0 = x 1 := congrFun hx 1
  have h2 : -x 2 = x 2 := congrFun hx 2
  have h1' : x 1 = 0 := h _ (neg_eq_iff_add_eq_zero.mp (h0.trans h1))
  funext i
  fin_cases i
  · exact h1.trans h1'
  · exact h1'
  · exact h _ (neg_eq_iff_add_eq_zero.mp h2)

/-- The theorem for this automorphism over the integers, with `n = 4`. -/
example : derivedSeries ℤ (Vec ℤ) (2 ^ 4 - 2) = ⊥ :=
  derivedSeries_eq_bot_of_regular_automorphism rotation (by norm_num) rotationHom_iterate_four
    (eq_zero_of_rotation_eq (by omega))

/-- An example with `n`-torsion: the additive group has exponent `3`, which divides `n = 12`. -/
example : derivedSeries ℤ (Vec (ZMod 3)) (2 ^ 12 - 2) = ⊥ := by
  refine derivedSeries_eq_bot_of_regular_automorphism rotation (by norm_num) ?_
    (eq_zero_of_rotation_eq (by decide))
  change (rotationHom : Vec (ZMod 3) →ₗ⁅ℤ⁆ Vec (ZMod 3))^[4 * 3] = id
  rw [Function.iterate_mul, rotationHom_iterate_four, Function.iterate_id]

/-- The vector `(1, 0, 0)`. -/
def e₀ : Vec A := ![1, 0, 0]

/-- The vector `(0, 0, 1)`. -/
def e₂ : Vec A := ![0, 0, 1]

/-- The Lie rings are not nilpotent when `1 ≠ 0`: `e₂` fixes `e₀` under the bracket. -/
example : ⁅(e₂ : Vec A), (e₀ : Vec A)⁆ = e₀ := by
  funext i
  fin_cases i
  · change (1 : A) * 1 - 0 * 0 = 1
    ring
  · change (0 : A) * 0 - 1 * 0 = 0
    ring
  · rfl

/-- Regularity cannot be dropped: the bound for `n = 1` fails for the identity of this Lie ring. -/
example : derivedSeries ℤ (Vec ℤ) (2 ^ 1 - 2) ≠ ⊥ := by
  intro h
  have h' : (e₀ : Vec ℤ) ∈ derivedSeries ℤ (Vec ℤ) (2 ^ 1 - 2) := trivial
  rw [h, LieSubmodule.mem_bot] at h'
  exact one_ne_zero (congrFun h' 0)

end LieAlgebra.RegularAutomorphismTests

end
