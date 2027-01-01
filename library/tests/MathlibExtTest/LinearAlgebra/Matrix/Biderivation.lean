/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Biderivation
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.NoncommRing

/-! # Tests for `MathlibExt.LinearAlgebra.Matrix.Biderivation` -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Biderivation

open MathlibExt.LinearAlgebra.Matrix.Biderivation

/-- The commutator bracket on complex `2 × 2` matrices, as a bilinear map. -/
noncomputable abbrev commutator₂ :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mul ℂ _ - (LinearMap.mul ℂ _).flip

theorem commutator₂_apply (x y : Matrix (Fin 2) (Fin 2) ℂ) : commutator₂ x y = x * y - y * x := by
  simp [commutator₂]

/-- The matrix unit `E i j` of complex `2 × 2` matrices. -/
noncomputable abbrev E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  single i j 1

/-! ### `n = 2`: the commutator itself, with constant `1` -/

-- The commutator obeys both Leibniz rules, and its constant is `1`.
example : ∃! c : ℂ, ∀ x y, commutator₂ x y = c • (x * y - y * x) := by
  refine (leibniz_iff_existsUnique_smul_commutator le_rfl commutator₂).1 ⟨fun x y z => ?_,
    fun x y z => ?_⟩ <;> simp only [commutator₂_apply] <;> noncomm_ring

example (c : ℂ) (hc : ∀ x y, commutator₂ x y = c • (x * y - y * x)) : c = 1 := by
  have huniq := (leibniz_iff_existsUnique_smul_commutator le_rfl commutator₂).1
    ⟨fun x y z => by simp only [commutator₂_apply]; noncomm_ring,
      fun x y z => by simp only [commutator₂_apply]; noncomm_ring⟩
  exact huniq.unique hc fun x y => by rw [commutator₂_apply, one_smul]

/-! ### `λ = 0`: the zero bracket -/

example (c : ℂ)
    (hc : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
      (0 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ) x y = c • (x * y - y * x)) : c = 0 := by
  have huniq := (leibniz_iff_existsUnique_smul_commutator le_rfl 0).1 ⟨by simp, by simp⟩
  exact huniq.unique hc fun x y => by simp

/-! ### The converse on a concrete triple -/

-- For `λ = 2` and `x = E₀₁`, `y = E₁₀`, `z = E₀₁`, the first Leibniz rule holds, and both sides
-- equal `2 E₀₁`.
example : (2 : ℂ) • (E 0 1 * E 1 0 * E 0 1 - E 0 1 * (E 0 1 * E 1 0)) =
    (2 : ℂ) • (E 0 1 * E 0 1 - E 0 1 * E 0 1) * E 1 0 +
      E 0 1 * ((2 : ℂ) • (E 1 0 * E 0 1 - E 0 1 * E 1 0)) :=
  (smul_commutator_leibniz (A := Matrix (Fin 2) (Fin 2) ℂ) (2 : ℂ)).1 _ _ _

example : (2 : ℂ) • (E 0 1 * E 1 0 * E 0 1 - E 0 1 * (E 0 1 * E 1 0)) = (2 : ℂ) • E 0 1 := by
  simp [E]

/-! ### Antisymmetry, Hermitian values and the canonical value -/

example (x y : Matrix (Fin 2) (Fin 2) ℂ) : commutator₂ x y = -commutator₂ y x :=
  antisymm_of_leibniz (fun x y => commutator₂ x y)
    (fun x y z => by simp only [commutator₂_apply]; noncomm_ring)
    (fun x y z => by simp only [commutator₂_apply]; noncomm_ring) x y

-- With `λ = 1`, some Hermitian pair has a non-Hermitian commutator.
example : ¬∀ x y : Matrix (Fin 2) (Fin 2) ℂ, x.IsHermitian → y.IsHermitian →
    (commutator₂ x y).IsHermitian := by
  rw [isHermitian_iff_re_eq_zero _ 1 fun x y => by rw [commutator₂_apply, one_smul]]
  simp

-- With `λ = i`, all values on Hermitian pairs are Hermitian.
example (x y : Matrix (Fin 2) (Fin 2) ℂ) (hx : x.IsHermitian) (hy : y.IsHermitian) :
    (Complex.I • (x * y - y * x)).IsHermitian :=
  (isHermitian_iff_re_eq_zero (fun x y => Complex.I • (x * y - y * x)) Complex.I
    fun _ _ => rfl).2 Complex.I_re x y hx hy

-- Dirac's normalization with `ħ = 1`.
example (x y : Matrix (Fin 2) (Fin 2) ℂ) (hx : x.IsHermitian) (hy : y.IsHermitian) :
    ((Complex.I * ((1 : ℝ) : ℂ))⁻¹ • (x * y - y * x)).IsHermitian :=
  (dirac_normalization one_ne_zero (fun x y => (Complex.I * ((1 : ℝ) : ℂ))⁻¹ • (x * y - y * x))
    fun x y => by
      rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero (by simp)), one_smul]).2
    x y hx hy

-- The commutator bracket never takes the value `1`.
example (q p : Matrix (Fin 2) (Fin 2) ℂ) : commutator₂ q p ≠ 1 :=
  leibniz_ne_one (fun x y => commutator₂ x y)
    (fun x y z => by simp only [commutator₂_apply]; noncomm_ring)
    (fun x y z => by simp only [commutator₂_apply]; noncomm_ring) q p

/-! ### `n = 1`: commutators vanish and the constant is not unique -/

example : ¬∃! c : ℂ, ∀ x y : Matrix (Fin 1) (Fin 1) ℂ, (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    c • (x * y - y * x) :=
  (not_existsUnique_of_subsingleton (R := ℂ) (ι := Fin 1) fun _ _ => 0).2.2

end MathlibExtTest.LinearAlgebra.Matrix.Biderivation
