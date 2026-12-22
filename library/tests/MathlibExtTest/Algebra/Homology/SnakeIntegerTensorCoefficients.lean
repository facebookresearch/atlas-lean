/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.SnakeIntegerBoundary
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientTransformations
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# A noninvertible tensor coefficient transformation kills an integral boundary

Tensoring with the integer module `ℤ/3ℤ` sends the doubled endpoint map
to an isomorphism. The first coefficient cokernel is therefore zero, so
the coefficient connecting map is zero. The raw kernel and cokernel
comparison equation proves that the image of the nonzero integral
boundary is zero as well.

The natural map `x ↦ 1 ⊗ x` from the identity functor to this tensor
functor is nonzero on the integer module and fails to be monic there.
Its induced coefficient snake morphism satisfies the connecting square.
The calculation uses neither preservation of kernels nor an assumed
comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SnakeIntegerTensorCoefficients

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.SnakeIntegerBoundary
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

/-- The coefficient object is the integer module of residues modulo three.

\(V_3=\mathbb Z/3\mathbb Z\).

Source: derived here. -/
abbrev V₃ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

/-- The coefficient functor tensors on the left with the residue module.

\(T(X)=V_3\otimes_{\mathbb Z}X\).

Source: derived here. -/
def tensorThree : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorLeft V₃

/-- Left tensoring is additive on module morphisms.

\(T(f+g)=T(f)+T(g)\).

Source: derived here. -/
instance : tensorThree.Additive := by
  dsimp [tensorThree]
  infer_instance

/-- Every element of a coefficient tensor module is annihilated by three.

\(3z=0\quad(z\in V_3\otimes_{\mathbb Z}X)\).

Source: derived here. -/
theorem tensor_three_zero (X : ModuleCat ℤ) (z : tensorThree.obj X) : (3 : ℤ) • z = 0 := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro a x
    rw [TensorProduct.smul_tmul']
    have h : (3 : ℤ) • a = 0 := by norm_num [zsmul_eq_mul]
    rw [h, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [smul_add, hx, hy, zero_add]

/-- Every morphism into a coefficient tensor module is annihilated by three.

\(3f=0\quad(f:Y\to T(X))\).

Source: derived here. -/
theorem tensor_three_morphism_zero {Y X : ModuleCat ℤ} (f : Y ⟶ tensorThree.obj X) :
    (3 : ℤ) • f = 0 := by
  ext y
  change (3 : ℤ) • f y = 0
  exact tensor_three_zero X (f y)

/-- Doubling twice is the identity on each coefficient tensor module.

\((2\,1_{T(X)})^2=1_{T(X)}\).

Source: derived here. -/
theorem tensor_double_comp (X : ModuleCat ℤ) :
    ((2 : ℤ) • 𝟙 (tensorThree.obj X)) ≫ ((2 : ℤ) • 𝟙 (tensorThree.obj X)) =
      𝟙 (tensorThree.obj X) := by
  ext x
  change (2 : ℤ) • ((2 : ℤ) • x) = x
  calc
    (2 : ℤ) • ((2 : ℤ) • x) = (4 : ℤ) • x := by rw [smul_smul]; norm_num
    _ = (3 : ℤ) • x + x := by
      rw [show (4 : ℤ) = 3 + 1 by norm_num, add_smul, one_smul]
    _ = x := by rw [tensor_three_zero, zero_add]

/-- Doubling is an isomorphism of the coefficient tensor module, with the same inverse.

\(2\,1_{T(X)}:T(X)\simeq T(X)\).

Source: derived here. -/
def tensorDoubleIso (X : ModuleCat ℤ) : tensorThree.obj X ≅ tensorThree.obj X where
  hom := (2 : ℤ) • 𝟙 _
  inv := (2 : ℤ) • 𝟙 _
  hom_inv_id := by exact tensor_double_comp X
  inv_hom_id := by exact tensor_double_comp X

/-- The mapped first endpoint is an isomorphism because it is coefficient doubling.

\(\operatorname{IsIso}(T(2\,1_Z))\).

Source: derived here. -/
theorem tensor_map_two_isIso : IsIso (tensorThree.map two) := by
  have h : tensorThree.map two = (tensorDoubleIso Z).hom := by
    simp [two, tensorDoubleIso, Functor.map_zsmul]
  rw [h]
  infer_instance

/-- The split integer rows produce the coefficient-image snake diagram.

\(\operatorname{Snake}(T(M))\).

Source: derived here. -/
def coefficientSnake : ShortComplex.SnakeInput (ModuleCat ℤ) :=
  snake.coefficientImage tensorThree splitting splitting

/-- The first coefficient cokernel projection is zero.

\((v^T_{23})_1=0\).

Source: derived here. -/
theorem coefficient_projection_zero : coefficientSnake.v₂₃.τ₁ = 0 := by
  letI := tensor_map_two_isIso
  apply (cancel_epi (tensorThree.map two)).1
  have h := congrArg ShortComplex.Hom.τ₁ coefficientSnake.w₁₃
  change tensorThree.map two ≫ coefficientSnake.v₂₃.τ₁ = 0 at h
  simpa only [comp_zero] using h

/-- The epic zero cokernel projection makes the entire coefficient connecting map zero.

\(\delta_T=0\).

Source: derived here. -/
theorem coefficient_delta_zero : coefficientSnake.δ = 0 := by
  have h : (𝟙 coefficientSnake.L₃.X₁) = 0 :=
    (cancel_epi coefficientSnake.v₂₃.τ₁).1 (by
      simp only [Category.comp_id, comp_zero, coefficient_projection_zero])
  calc
    coefficientSnake.δ = coefficientSnake.δ ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = coefficientSnake.δ ≫ 0 := by rw [h]
    _ = 0 := by simp only [comp_zero]

/-- The raw comparison formula sends the nonzero integral boundary to zero.

\(T(\delta)=\kappa_3\star\delta_T\star\zeta_1=0\).

Source: derived here. -/
theorem tensor_map_delta_zero : tensorThree.map snake.δ = 0 := by
  calc
    tensorThree.map snake.δ = (snake.coefficientKernelComparison tensorThree).τ₃ ≫
        coefficientSnake.δ ≫ (snake.coefficientCokernelComparison tensorThree).τ₁ :=
      snake.map_δ_coefficientImage tensorThree splitting splitting
    _ = 0 := by rw [coefficient_delta_zero, zero_comp, comp_zero]

/-- The coefficient transformation sends a vector to the tensor with the identity residue.

\(\eta_X(x)=1\otimes x\).

Source: derived here. -/
def unit : 𝟭 (ModuleCat ℤ) ⟶ tensorThree where
  app X := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 3) X (1 : ZMod 3))
  naturality := by
    intro X Y f
    ext x
    change (1 : ZMod 3) ⊗ₜ[ℤ] f x = tensorThree.map f ((1 : ZMod 3) ⊗ₜ[ℤ] x)
    rfl

/-- The coefficient transformation is nonzero on the integer module.

\(\eta_Z\ne0\).

Source: derived here. -/
theorem unit_Z_ne_zero : unit.app Z ≠ 0 := by
  intro h
  have v := congrArg (fun f : Z ⟶ tensorThree.obj Z => f (1 : ℤ)) h
  have w := congrArg (TensorProduct.rid ℤ (ZMod 3)) v
  norm_num [unit, tensorThree] at w

/-- The integer three lies in the kernel of the coefficient transformation.

\(\eta_Z(3)=0\).

Source: derived here. -/
theorem unit_Z_three : unit.app Z (3 : ℤ) = 0 := by
  change (1 : ZMod 3) ⊗ₜ[ℤ] (3 : ℤ) = 0
  rw [show (3 : ℤ) = (3 : ℤ) • (1 : ℤ) by norm_num, TensorProduct.tmul_smul]
  exact tensor_three_zero Z ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))

/-- The coefficient transformation fails monicity on the integer module.

\(\neg\operatorname{Mono}(\eta_Z)\).

Source: derived here. -/
theorem unit_Z_not_mono : ¬ Mono (unit.app Z) := by
  intro h
  have inj := (ModuleCat.mono_iff_injective (unit.app Z)).1 h
  have e : unit.app Z (3 : ℤ) = unit.app Z (0 : ℤ) := by
    simpa only [map_zero] using unit_Z_three
  have v := inj e
  norm_num at v

/-- The same component is therefore not an isomorphism.

\(\neg\operatorname{IsIso}(\eta_Z)\).

Source: derived here. -/
theorem unit_Z_not_isIso : ¬ IsIso (unit.app Z) := by
  intro h
  letI := h
  exact unit_Z_not_mono (inferInstance)

/-- Naturality sends the nonzero integral boundary to zero after the target coefficient map.

\(\delta\star\eta_{(\operatorname{coker}M)_1}=0\).

Source: derived here. -/
theorem boundary_unit_zero : snake.δ ≫ unit.app snake.L₃.X₁ = 0 := by
  have h := unit.naturality snake.δ
  change snake.δ ≫ unit.app snake.L₃.X₁ = unit.app snake.L₀.X₃ ≫ tensorThree.map snake.δ at h
  rw [tensor_map_delta_zero, comp_zero] at h
  exact h

/-- The induced coefficient snake morphism satisfies the connecting square.

\(\delta_1\star\theta_3=\theta_0\star\delta_T\).

Source: derived here. -/
theorem coefficient_connecting_square :
    (snake.coefficientImage (𝟭 (ModuleCat ℤ)) splitting splitting).δ ≫
        (snake.coefficientImageMap (𝟭 (ModuleCat ℤ)) tensorThree splitting splitting unit).f₃.τ₁ =
      (snake.coefficientImageMap (𝟭 (ModuleCat ℤ)) tensorThree splitting splitting unit).f₀.τ₃ ≫
        coefficientSnake.δ :=
  ShortComplex.SnakeInput.naturality_δ
    (snake.coefficientImageMap (𝟭 (ModuleCat ℤ)) tensorThree splitting splitting unit)

/-- The target side of this connecting square vanishes under the noninvertible transformation.

\(\delta_1\star\theta_3=0\).

Source: derived here. -/
theorem coefficient_boundary_after_unit_zero :
    (snake.coefficientImage (𝟭 (ModuleCat ℤ)) splitting splitting).δ ≫
        (snake.coefficientImageMap (𝟭 (ModuleCat ℤ)) tensorThree splitting splitting unit).f₃.τ₁ =
      0 := by
  rw [coefficient_connecting_square, coefficient_delta_zero, comp_zero]

end MathlibExtTest.SnakeIntegerTensorCoefficients
