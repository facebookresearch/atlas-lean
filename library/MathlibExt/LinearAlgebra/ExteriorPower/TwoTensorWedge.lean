/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.FinCases

/-!
# Tensor multiplication into the second exterior power

The degree-one exterior equivalence transports the native wedge product
to a linear map from the ordinary tensor square. A pure tensor maps to
the corresponding two-vector wedge. The exterior generators span degree
two, so this map is surjective without a freeness or characteristic
assumption. It also commutes with arbitrary linear maps of the modules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- The degree-one equivalence transports native wedge multiplication to the tensor square.

\(\mu:M\otimes_R M\to\bigwedge_R^2M\).

Source: derived here. -/
def twoTensorWedge : M ⊗[R] M →ₗ[R] ⋀[R]^2 M :=
  (TensorProduct.lift (wedge R M 1 1)).comp
    (TensorProduct.map (oneEquiv R M).symm.toLinearMap (oneEquiv R M).symm.toLinearMap)

/-- Multiplying a pure tensor gives its degree-two wedge generator.

\(\mu(x\otimes y)=x\wedge y\).

Source: derived here. -/
theorem twoTensorWedge_tmul (x y : M) :
    twoTensorWedge R M (x ⊗ₜ[R] y) = ιMulti R 2 ![x, y] := by
  have hx : (oneEquiv R M).symm x = ιMulti R 1 (fun _ => x) := by
    apply (oneEquiv R M).injective
    simp only [LinearEquiv.apply_symm_apply, oneEquiv_ιMulti]
  have hy : (oneEquiv R M).symm y = ιMulti R 1 (fun _ => y) := by
    apply (oneEquiv R M).injective
    simp only [LinearEquiv.apply_symm_apply, oneEquiv_ιMulti]
  change wedge R M 1 1 ((oneEquiv R M).symm x) ((oneEquiv R M).symm y) = _
  rw [hx, hy]
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti R 1 (fun _ => x) *
      ExteriorAlgebra.ιMulti R 1 (fun _ => y) = ExteriorAlgebra.ιMulti R 2 ![x, y]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- All degree-two exterior generators lie in the range of tensor multiplication.

\(\operatorname{range}(\iota_2)\subseteq\operatorname{range}(\mu)\).

Source: derived here. -/
theorem range_ιMulti_le_range_twoTensorWedge :
    Set.range (ιMulti R 2 (M := M)) ⊆ LinearMap.range (twoTensorWedge R M) := by
  rintro z ⟨v, rfl⟩
  refine ⟨v 0 ⊗ₜ[R] v 1, ?_⟩
  rw [twoTensorWedge_tmul]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Tensor multiplication is surjective because the wedge generators span the second exterior power.

\(\operatorname{Surjective}(\mu)\).

Source: derived here. -/
theorem twoTensorWedge_surjective : Function.Surjective (twoTensorWedge R M) := by
  apply LinearMap.range_eq_top.mp
  apply le_antisymm le_top
  rw [← ιMulti_span (R := R) (M := M) (n := 2)]
  exact Submodule.span_le.mpr (range_ιMulti_le_range_twoTensorWedge R M)

variable {N : Type uN} [AddCommGroup N] [Module R N]

/-- Tensor multiplication commutes with the exterior and tensor maps induced by a linear map.

\(\bigwedge^2f\circ\mu_M=\mu_N\circ(f\otimes f)\).

Source: derived here. -/
theorem twoTensorWedge_naturality (f : M →ₗ[R] N) :
    (map 2 f).comp (twoTensorWedge R M) =
      (twoTensorWedge R N).comp (TensorProduct.map f f) := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.inductionOn z ?_ ?_
  · intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, twoTensorWedge_tmul,
      map_apply_ιMulti]
    congr 1
    funext i
    fin_cases i <;> rfl
  · intro x y hx hy
    simp only [map_add, hx, hy]

end exteriorPower
