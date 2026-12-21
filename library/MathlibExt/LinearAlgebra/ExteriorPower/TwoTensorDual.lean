/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorImage
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic.Ring

/-!
# Dual determinants and the intrinsic signed image

Composing the native tensor map of two linear forms with its scalar left
unitor evaluates a signed wedge as a determinant. A repeated linear form
annihilates the image in every characteristic. For a module with a basis,
the converse follows by testing a coordinate form and sums of two such
forms, which recover both diagonal and skew-coordinate conditions.

The basis is used only for this converse. All determinant and naturality
identities hold for arbitrary modules over a commutative ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]

/-- The ordered pair of linear forms evaluates signed unshuffle as a determinant.

\(E_{\varphi\psi}(\delta(x\wedge y))=\varphi(x)\psi(y)-\varphi(y)\psi(x)\).

Source: derived here. -/
theorem twoTensorUnshuffle_dual_ιMulti (φ ψ : Module.Dual R M) (v : Fin 2 → M) :
    ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ ψ))
        (twoTensorUnshuffle R M (ιMulti R 2 v)) =
      φ (v 0) * ψ (v 1) - φ (v 1) * ψ (v 0) := by
  simp only [twoTensorUnshuffle_ιMulti, LinearMap.comp_apply, map_sub,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- Repeating a linear form annihilates the signed degree-two inclusion.

\(E_{\varphi\varphi}\circ\delta=0\).

Source: derived here. -/
theorem dual_diagonal_comp_twoTensorUnshuffle (φ : Module.Dual R M) :
    ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ)).comp
      (twoTensorUnshuffle R M) = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ))
      (twoTensorUnshuffle R M (ιMulti R 2 v)) = 0
  rw [twoTensorUnshuffle_dual_ιMulti, mul_comm (φ (v 1)), sub_self]

/-- Pulling two linear forms back through a module map preserves the signed determinant.

\(E_{\varphi\psi}\delta_N\wedge^2 f=E_{\varphi f,\psi f}\delta_M\).

Source: derived here. -/
theorem twoTensorUnshuffle_dual_naturality
    {N : Type uN} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (φ ψ : Module.Dual R N) :
    ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ ψ)).comp
        ((twoTensorUnshuffle R N).comp (map 2 f)) =
      ((TensorProduct.lid R R).toLinearMap.comp
        (TensorProduct.map (φ.comp f) (ψ.comp f))).comp (twoTensorUnshuffle R M) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ ψ))
      (twoTensorUnshuffle R N (map 2 f (ιMulti R 2 v))) =
    ((TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (φ.comp f) (ψ.comp f)))
        (twoTensorUnshuffle R M (ιMulti R 2 v))
  rw [map_apply_ιMulti, twoTensorUnshuffle_dual_ιMulti, twoTensorUnshuffle_dual_ιMulti]
  rfl

/-- A signed-image tensor is annihilated by every repeated linear form.

\(t\in\operatorname{im}\delta\Longrightarrow E_{\varphi\varphi}(t)=0\).

Source: derived here. -/
theorem dual_diagonal_eq_zero_of_mem_range_twoTensorUnshuffle
    {t : M ⊗[R] M} (ht : t ∈ LinearMap.range (twoTensorUnshuffle R M))
    (φ : Module.Dual R M) :
    ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ)) t = 0 := by
  obtain ⟨a, rfl⟩ := ht
  exact LinearMap.congr_fun (dual_diagonal_comp_twoTensorUnshuffle R φ) a

private theorem dual_diagonal_sum (φ ψ : Module.Dual R M) (t : M ⊗[R] M) :
    ((TensorProduct.lid R R).toLinearMap.comp
        (TensorProduct.map (φ + ψ) (φ + ψ))) t =
      ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ)) t +
        ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ ψ)) t +
        ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map ψ φ)) t +
        ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map ψ ψ)) t := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, smul_eq_mul, LinearMap.add_apply]
    ring
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel

section Basis

variable {I : Type uI} [LinearOrder I] (b : Module.Basis I R M)

private theorem tensorCoordinate_eq_dual (t : M ⊗[R] M) (i j : I) :
    (b.tensorProduct b).repr t (i, j) =
      ((TensorProduct.lid R R).toLinearMap.comp
        (TensorProduct.map (b.coord i) (b.coord j))) t := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro x y
    simp only [Module.Basis.tensorProduct_repr_tmul_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  · intro x y hx hy
    simp only [map_add, Finsupp.add_apply, hx, hy]

include b in
/-- For a based module, quadratic dual annihilation characterizes the signed image.

\(t\in\operatorname{im}\delta\iff\forall\varphi,\ E_{\varphi\varphi}(t)=0\).

Source: derived here. -/
theorem mem_range_twoTensorUnshuffle_iff_dual_diagonal (t : M ⊗[R] M) :
    t ∈ LinearMap.range (twoTensorUnshuffle R M) ↔
      ∀ φ : Module.Dual R M,
        ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map φ φ)) t = 0 := by
  constructor
  · intro ht φ
    exact dual_diagonal_eq_zero_of_mem_range_twoTensorUnshuffle R ht φ
  · intro h
    apply (mem_range_twoTensorUnshuffle_iff_coordinates R b t).mpr
    have hd (i : I) : (b.tensorProduct b).repr t (i, i) = 0 := by
      rw [tensorCoordinate_eq_dual]
      exact h (b.coord i)
    refine ⟨hd, ?_⟩
    intro i j
    have hs := h (b.coord i + b.coord j)
    rw [dual_diagonal_sum] at hs
    rw [← tensorCoordinate_eq_dual R b t i i,
      ← tensorCoordinate_eq_dual R b t i j,
      ← tensorCoordinate_eq_dual R b t j i,
      ← tensorCoordinate_eq_dual R b t j j, hd i, hd j] at hs
    simpa only [zero_add, add_zero] using hs

include b in
/-- The intrinsic signed image is an intersection of kernels of quadratic dual evaluations.

\(\operatorname{im}\delta=\bigcap_{\varphi}\ker E_{\varphi\varphi}\).

Source: derived here. -/
theorem range_twoTensorUnshuffle_eq_iInf_dual_diagonal :
    LinearMap.range (twoTensorUnshuffle R M) =
      ⨅ φ : Module.Dual R M,
        LinearMap.ker ((TensorProduct.lid R R).toLinearMap.comp
          (TensorProduct.map φ φ)) := by
  ext t
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using
    mem_range_twoTensorUnshuffle_iff_dual_diagonal R b t

end Basis

end exteriorPower
