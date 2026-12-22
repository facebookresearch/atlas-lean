/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.SnakeIntegerBoundary
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientConnecting
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tensoring with the residue module preserves a nonzero boundary class

Tensor the integral split-row diagram with `ℤ/2ℤ`. Multiplication of the
two residue factors reads the image of the connecting point as one, so
the mapped boundary remains nonzero. The raw comparison equation then
shows that the coefficient connecting map is nonzero as well.

The same coefficient functor sends the monic doubling map on the
integer module to zero on a nonzero tensor module. This gives a concrete
loss of monicity without assuming any comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SnakeIntegerTensorTwoBoundary

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.SnakeIntegerBoundary
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

/-- The coefficient functor tensors on the left with the residues modulo two.

\(T_2(X)=(\mathbb Z/2\mathbb Z)\otimes_{\mathbb Z}X\).

Source: derived here. -/
def tensorTwo : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorLeft V

/-- This coefficient functor is additive.

\(T_2(f+g)=T_2(f)+T_2(g)\).

Source: derived here. -/
instance : tensorTwo.Additive := by
  dsimp [tensorTwo]
  infer_instance

/-- Multiplication of the two residue factors defines a tensor readout.

\(\mu(a\otimes b)=ab\).

Source: derived here. -/
def tensorReadout : tensorTwo.obj V ⟶ V :=
  ModuleCat.tensorLift (fun a b : ZMod 2 => a * b)
    (by intro a b c; exact add_mul a b c)
    (by intro r a b; simp [zsmul_eq_mul, mul_assoc])
    (by intro a b c; exact mul_add a b c)
    (by intro r a b; simp [zsmul_eq_mul, mul_assoc, mul_left_comm])

/-- The tensor image of reduction is nonzero, detected on the identity pure tensor.

\(T_2(\rho)\ne0\).

Source: derived here. -/
theorem tensor_map_reduction_ne_zero : tensorTwo.map reduction ≠ 0 := by
  intro h
  have v := congrArg
    (fun f : tensorTwo.obj Z ⟶ tensorTwo.obj V =>
      f ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))) h
  have w := congrArg (fun x : tensorTwo.obj V => tensorReadout x) v
  norm_num [tensorTwo, tensorReadout, reduction] at w

/-- The image of the integral connecting map is nonzero.

\(T_2(\delta)\ne0\).

Source: derived here. -/
theorem tensor_map_delta_ne_zero : tensorTwo.map snake.δ ≠ 0 := by
  intro h
  apply tensor_map_reduction_ne_zero
  have e := congrArg tensorTwo.map kernelPoint_delta_readout
  rw [Functor.map_comp, Functor.map_comp, h, zero_comp, comp_zero] at e
  exact e.symm

/-- Recomputing the coefficient kernel and cokernel gives a coefficient snake diagram.

\(\operatorname{Snake}(T_2(M))\).

Source: derived here. -/
def coefficientSnake : ShortComplex.SnakeInput (ModuleCat ℤ) :=
  snake.coefficientImage tensorTwo splitting splitting

/-- The coefficient connecting map is nonzero without an invertible comparison premise.

\(\delta_{T_2}\ne0\).

Source: derived here. -/
theorem coefficient_delta_ne_zero : coefficientSnake.δ ≠ 0 := by
  intro h
  apply tensor_map_delta_ne_zero
  calc
    tensorTwo.map snake.δ = (snake.coefficientKernelComparison tensorTwo).τ₃ ≫
        coefficientSnake.δ ≫ (snake.coefficientCokernelComparison tensorTwo).τ₁ :=
      snake.map_δ_coefficientImage tensorTwo splitting splitting
    _ = 0 := by rw [h, zero_comp, comp_zero]

/-- Doubling annihilates every coefficient tensor element.

\(2x=0\quad(x\in T_2(X))\).

Source: derived here. -/
theorem tensor_two_zero (X : ModuleCat ℤ) (x : tensorTwo.obj X) : (2 : ℤ) • x = 0 := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a y
    rw [TensorProduct.smul_tmul']
    have h : (2 : ℤ) • a = 0 := by norm_num [zsmul_eq_mul]
    rw [h, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [smul_add, hx, hy, zero_add]

/-- The identity pure tensor in the integer coefficient module is nonzero.

\(1\otimes1\ne0\quad\text{in }T_2(Z)\).

Source: derived here. -/
theorem tensor_point_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : tensorTwo.obj Z) ≠ 0 := by
  intro h
  have w := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  norm_num at w

/-- Doubling is monic on the integer module.

\(\operatorname{Mono}(2\,1_Z)\).

Source: derived here. -/
theorem two_mono : Mono two := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  have e : (2 : ℤ) * x = 2 * y := by
    simpa [two, smul_eq_mul, zsmul_eq_mul] using h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) e

/-- Tensoring sends this monic doubling map to zero.

\(T_2(2\,1_Z)=0\).

Source: derived here. -/
theorem tensor_map_two_zero : tensorTwo.map two = 0 := by
  have h : tensorTwo.map two = (2 : ℤ) • 𝟙 (tensorTwo.obj Z) := by
    simp [two, Functor.map_zsmul]
  rw [h]
  ext x
  change (2 : ℤ) • x = 0
  exact tensor_two_zero Z x

/-- The zero image on a nonzero coefficient object fails monicity.

\(\neg\operatorname{Mono}(T_2(2\,1_Z))\).

Source: derived here. -/
theorem tensor_map_two_not_mono : ¬ Mono (tensorTwo.map two) := by
  intro h
  have inj := (ModuleCat.mono_iff_injective (tensorTwo.map two)).1 h
  have e : tensorTwo.map two ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      tensorTwo.map two (0 : tensorTwo.obj Z) := by rw [tensor_map_two_zero]; rfl
  exact tensor_point_ne_zero (inj e)

end MathlibExtTest.SnakeIntegerTensorTwoBoundary
