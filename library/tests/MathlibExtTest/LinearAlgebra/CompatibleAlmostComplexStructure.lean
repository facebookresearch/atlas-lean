/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CompatibleAlmostComplexStructure

/-! # Tests for `MathlibExt.LinearAlgebra.CompatibleAlmostComplexStructure`

On `ℝ²` (as `Fin 2 → ℝ`, with its supremum norm), with the standard symplectic form
`ω x y = x₀ y₁ - x₁ y₀` and the rotation `J (a, b) = (-b, a)`:

* `J` is `ω`-compatible, since `ω v (J v) = a² + b²` and `ω (J x) (J y) = ω x y`;
* the conjugate structure `-J` is not `ω`-tame, since `ω v (-J v) = -(a² + b²)`;
* `g_J u v = ω u (J v) = u₀ v₀ + u₁ v₁` is the standard inner product, computed directly, and
  the theorem gives an open set of tame endomorphisms.
-/

namespace MathlibExtTest.LinearAlgebra.CompatibleAlmostComplexStructure

open AlmostComplexStructure

/-- The standard symplectic form `ω x y = x₀ y₁ - x₁ y₀` on `ℝ²`. -/
private noncomputable def ω₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x x' y => by simp only [Pi.add_apply]; ring) (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring) (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem ω₀_apply (x y : Fin 2 → ℝ) : ω₀ x y = x 0 * y 1 - x 1 * y 0 :=
  rfl

private theorem ω₀_isAlt : ω₀.IsAlt := fun x => by rw [ω₀_apply]; ring

private theorem ω₀_nondegenerate : ω₀.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft ω₀_isAlt.isRefl).2 fun x hx => ?_
  have h0 := hx (Pi.single 1 1)
  have h1 := hx (Pi.single 0 1)
  simp [ω₀_apply] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · simpa using h1

/-- The rotation `J (a, b) = (-b, a)` on `ℝ²`. -/
private noncomputable def J₀ : AlmostComplexStructure (Fin 2 → ℝ) where
  toLinearMap :=
    { toFun := fun x => ![-x 1, x 0]
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by
        funext i
        fin_cases i <;> simp }
  apply_apply' := fun x => by
    funext i
    fin_cases i <;> simp

private theorem J₀_apply_zero (x : Fin 2 → ℝ) : J₀ x 0 = -x 1 :=
  rfl

private theorem J₀_apply_one (x : Fin 2 → ℝ) : J₀ x 1 = x 0 :=
  rfl

/-- The rotation is compatible with the standard symplectic form. -/
example : J₀.IsCompatible ω₀ := by
  refine ⟨fun v hv => ?_, fun u v => ?_⟩
  · rw [ω₀_apply, J₀_apply_zero, J₀_apply_one]
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      simp only [not_or, ne_eq, not_not] at h
      exact hv (by funext i; fin_cases i <;> simp [h.1, h.2])
    rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (v 1)]
  · rw [ω₀_apply, ω₀_apply, J₀_apply_zero, J₀_apply_one, J₀_apply_zero, J₀_apply_one]
    ring

/-- The conjugate rotation `-J` is not tame. -/
example : ¬ (-J₀).IsTame ω₀ := by
  intro h
  have h1 := h (Pi.single 0 1) (by simp)
  simp only [ω₀_apply, AlmostComplexStructure.neg_apply, Pi.neg_apply, J₀_apply_zero,
    J₀_apply_one] at h1
  norm_num at h1

/-- For the rotation, `g_J` is the standard inner product, and the tame endomorphisms form an
open set. -/
example :
    (∀ u v : Fin 2 → ℝ, ω₀ u (J₀ v) = u 0 * v 0 + u 1 * v 1) ∧
      IsOpen {T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) | ∀ v, v ≠ 0 → 0 < ω₀ v (T v)} := by
  refine ⟨fun u v => ?_,
    (isCompatible_inner_hermitian_isOpen_isTame ω₀_isAlt ω₀_nondegenerate).2.1⟩
  rw [ω₀_apply, J₀_apply_zero, J₀_apply_one]
  ring

end MathlibExtTest.LinearAlgebra.CompatibleAlmostComplexStructure
