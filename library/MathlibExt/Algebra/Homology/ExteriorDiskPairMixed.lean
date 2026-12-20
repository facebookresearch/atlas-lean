/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration
public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorWedge
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The mixed cycle and readout for a disk-pair exterior complex

The exterior product decomposition supplies the degree-`(1,1)`
injection and projection. Transporting their two factors through
`oneEquiv` gives a split tensor-module component. Its injection is killed
by the first exterior projection, and its readout kills the second
exterior inclusion. These are the cycle and boundary conditions needed
for degree-one homology of the exterior disk pair.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  (N : Type uN) [AddCommGroup N] [Module R N]

local notation "p₁₁" => (⟨(1, 1), rfl⟩ : ProductFiltration.Index 2)
local notation "p₀₂" => (⟨(0, 2), rfl⟩ : ProductFiltration.Index 2)
local notation "p₂₀" => (⟨(2, 0), rfl⟩ : ProductFiltration.Index 2)

/-- The mixed tensor cycle is the product injection in weight `(1,1)`.

\(\iota_{11}:M\otimes_R N\to\Lambda^2(M\times N)\).

Source: derived here. -/
def diskPairMixedLift : M ⊗[R] N →ₗ[R] ⋀[R]^2 (M × N) :=
  (ProductFiltration.injection R M N 2 p₁₁).comp
    (TensorProduct.map (oneEquiv R M).symm.toLinearMap (oneEquiv R N).symm.toLinearMap)

/-- The mixed readout is the product coordinate in weight `(1,1)`.

\(\pi_{11}:\Lambda^2(M\times N)\to M\otimes_R N\).

Source: derived here. -/
def diskPairMixedReadout : ⋀[R]^2 (M × N) →ₗ[R] M ⊗[R] N :=
  (TensorProduct.map (oneEquiv R M).toLinearMap (oneEquiv R N).toLinearMap).comp
    (ProductFiltration.coordinate R M N 2 p₁₁)

private theorem zeroEquiv_coe_one :
    ((zeroEquiv R M).symm 1 : ExteriorAlgebra R M) = 1 := by
  rw [zeroEquiv_symm_apply]
  change (1 : R) • ExteriorAlgebra.ιMulti R 0 _ = 1
  rw [one_smul, ExteriorAlgebra.ιMulti_zero_apply]

private theorem oneEquiv_coe (m : M) :
    ((oneEquiv R M).symm m : ExteriorAlgebra R M) = ExteriorAlgebra.ι R m := by
  rw [oneEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti R 1 (fun _ => m) = ExteriorAlgebra.ι R m
  simp [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ]

/-- The mixed cycle has the ordered wedge formula with coefficient one.

\(\iota_{11}(m\otimes n)=\operatorname{inl}(m)\wedge\operatorname{inr}(n)\).

Source: derived here. -/
theorem diskPairMixedLift_tmul (m : M) (n : N) :
    diskPairMixedLift R M N (m ⊗ₜ[R] n) =
      twoTensorWedge R (M × N)
        ((LinearMap.inl R M N m) ⊗ₜ[R] (LinearMap.inr R M N n)) := by
  change ProductFiltration.injection R M N 2 p₁₁
      (TensorProduct.map (oneEquiv R M).symm.toLinearMap
        (oneEquiv R N).symm.toLinearMap (m ⊗ₜ[R] n)) = _
  rw [TensorProduct.map_tmul]
  apply Subtype.ext
  change ((productEquiv R M N 2).symm
      (DirectSum.of _ p₁₁ ((oneEquiv R M).symm m ⊗ₜ[R] (oneEquiv R N).symm n)) :
        ExteriorAlgebra R (M × N)) = _
  rw [productEquiv_symm_mixed, oneEquiv_coe R M, oneEquiv_coe R N,
    ExteriorAlgebra.map_ι, ExteriorAlgebra.map_ι, twoTensorWedge_tmul]
  change ExteriorAlgebra.ι R (LinearMap.inl R M N m) *
      ExteriorAlgebra.ι R (LinearMap.inr R M N n) =
    ExteriorAlgebra.ιMulti R 2 ![LinearMap.inl R M N m, LinearMap.inr R M N n]
  simp [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ]

private theorem injection_zero_two (x : ⋀[R]^2 N) :
    ProductFiltration.injection R M N 2 p₀₂ ((zeroEquiv R M).symm 1 ⊗ₜ[R] x) =
      map 2 (LinearMap.inr R M N) x := by
  apply Subtype.ext
  change ((productEquiv R M N 2).symm
      (DirectSum.of _ p₀₂ ((zeroEquiv R M).symm 1 ⊗ₜ[R] x)) :
        ExteriorAlgebra R (M × N)) = ExteriorAlgebra.map (LinearMap.inr R M N) x
  rw [productEquiv_symm_mixed, zeroEquiv_coe_one R M, map_one, one_mul]

private theorem injection_two_zero (x : ⋀[R]^2 M) :
    ProductFiltration.injection R M N 2 p₂₀ (x ⊗ₜ[R] (zeroEquiv R N).symm 1) =
      map 2 (LinearMap.inl R M N) x := by
  apply Subtype.ext
  change ((productEquiv R M N 2).symm
      (DirectSum.of _ p₂₀ (x ⊗ₜ[R] (zeroEquiv R N).symm 1)) :
        ExteriorAlgebra R (M × N)) = ExteriorAlgebra.map (LinearMap.inl R M N) x
  rw [productEquiv_symm_mixed, zeroEquiv_coe_one R N, map_one, mul_one]

/-- The first extreme injection is its scalar coefficient times the first exterior inclusion.

\(i_{20}(x\otimes y)=\varepsilon_N(y)\,\Lambda^2(\operatorname{inl})(x)\).

Source: derived here. -/
theorem diskPairInjection_two_zero (x : ⋀[R]^2 M) (y : ⋀[R]^0 N) :
    ProductFiltration.injection R M N 2 p₂₀ (x ⊗ₜ[R] y) =
      zeroEquiv R N y • map 2 (LinearMap.inl R M N) x := by
  have hy : y = zeroEquiv R N y • (zeroEquiv R N).symm 1 := by
    apply (zeroEquiv R N).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    ProductFiltration.injection R M N 2 p₂₀ (x ⊗ₜ[R] y) =
        ProductFiltration.injection R M N 2 p₂₀
          (x ⊗ₜ[R] (zeroEquiv R N y • (zeroEquiv R N).symm 1)) :=
      congrArg (fun z => ProductFiltration.injection R M N 2 p₂₀ (x ⊗ₜ[R] z)) hy
    _ = zeroEquiv R N y • ProductFiltration.injection R M N 2 p₂₀
        (x ⊗ₜ[R] (zeroEquiv R N).symm 1) := by rw [TensorProduct.tmul_smul, map_smul]
    _ = _ := congrArg (zeroEquiv R N y • ·) (injection_two_zero R M N x)

/-- The second extreme product injection is its scalar coefficient times the second inclusion.

\(i_{02}(x\otimes y)=\varepsilon_M(x)\,\Lambda^2(\operatorname{inr})(y)\).

Source: derived here. -/
theorem diskPairInjection_zero_two (x : ⋀[R]^0 M) (y : ⋀[R]^2 N) :
    ProductFiltration.injection R M N 2 p₀₂ (x ⊗ₜ[R] y) =
      zeroEquiv R M x • map 2 (LinearMap.inr R M N) y := by
  have hx : x = zeroEquiv R M x • (zeroEquiv R M).symm 1 := by
    apply (zeroEquiv R M).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    ProductFiltration.injection R M N 2 p₀₂ (x ⊗ₜ[R] y) =
        ProductFiltration.injection R M N 2 p₀₂
          ((zeroEquiv R M x • (zeroEquiv R M).symm 1) ⊗ₜ[R] y) :=
      congrArg (fun z => ProductFiltration.injection R M N 2 p₀₂ (z ⊗ₜ[R] y)) hx
    _ = zeroEquiv R M x • ProductFiltration.injection R M N 2 p₀₂
        ((zeroEquiv R M).symm 1 ⊗ₜ[R] y) := by rw [← TensorProduct.smul_tmul', map_smul]
    _ = _ := congrArg (zeroEquiv R M x • ·) (injection_zero_two R M N y)

/-- The mixed cycle is annihilated by the first exterior projection.

\(\Lambda^2(\operatorname{fst})\circ\iota_{11}=0\).

Source: derived here. -/
theorem diskPairMixedLift_fst :
    (map 2 (LinearMap.fst R M N)).comp (diskPairMixedLift R M N) = 0 := by
  apply TensorProduct.ext
  intro m n
  change map 2 (LinearMap.fst R M N) (diskPairMixedLift R M N (m ⊗ₜ[R] n)) = 0
  rw [diskPairMixedLift_tmul, twoTensorWedge_tmul, map_apply_ιMulti]
  exact (ιMulti R 2).map_coord_zero (1 : Fin 2) (by rfl)

/-- The mixed cycle is also annihilated by the second exterior projection.

\(\Lambda^2(\operatorname{snd})\circ\iota_{11}=0\).

Source: derived here. -/
theorem diskPairMixedLift_snd :
    (map 2 (LinearMap.snd R M N)).comp (diskPairMixedLift R M N) = 0 := by
  apply TensorProduct.ext
  intro m n
  change map 2 (LinearMap.snd R M N) (diskPairMixedLift R M N (m ⊗ₜ[R] n)) = 0
  rw [diskPairMixedLift_tmul, twoTensorWedge_tmul, map_apply_ιMulti]
  exact (ιMulti R 2).map_coord_zero (0 : Fin 2) (by rfl)

/-- The mixed readout is annihilated by the second exterior inclusion.

\(\pi_{11}\circ\Lambda^2(\operatorname{inr})=0\).

Source: derived here. -/
theorem diskPairMixedReadout_inr :
    (diskPairMixedReadout R M N).comp (map 2 (LinearMap.inr R M N)) = 0 := by
  apply LinearMap.ext
  intro x
  change TensorProduct.map (oneEquiv R M).toLinearMap (oneEquiv R N).toLinearMap
    (ProductFiltration.coordinate R M N 2 p₁₁ (map 2 (LinearMap.inr R M N) x)) = 0
  rw [← injection_zero_two R M N x,
    ProductFiltration.coordinate_injection_ne R M N 2 p₁₁ p₀₂ (by decide), map_zero]

/-- The mixed readout annihilates the first exterior inclusion as well.

\(\pi_{11}\circ\Lambda^2(\operatorname{inl})=0\).

Source: derived here. -/
theorem diskPairMixedReadout_inl :
    (diskPairMixedReadout R M N).comp (map 2 (LinearMap.inl R M N)) = 0 := by
  apply LinearMap.ext
  intro x
  change TensorProduct.map (oneEquiv R M).toLinearMap (oneEquiv R N).toLinearMap
    (ProductFiltration.coordinate R M N 2 p₁₁ (map 2 (LinearMap.inl R M N) x)) = 0
  rw [← injection_two_zero R M N x,
    ProductFiltration.coordinate_injection_ne R M N 2 p₁₁ p₂₀ (by decide), map_zero]

/-- The mixed readout retracts the mixed cycle for arbitrary modules.

\(\pi_{11}\circ\iota_{11}=\mathrm{id}_{M\otimes_R N}\).

Source: derived here. -/
theorem diskPairMixedReadout_lift :
    (diskPairMixedReadout R M N).comp (diskPairMixedLift R M N) = LinearMap.id := by
  apply TensorProduct.ext
  intro m n
  change TensorProduct.map (oneEquiv R M).toLinearMap (oneEquiv R N).toLinearMap
      (ProductFiltration.coordinate R M N 2 p₁₁
        (ProductFiltration.injection R M N 2 p₁₁
          (TensorProduct.map (oneEquiv R M).symm.toLinearMap
            (oneEquiv R N).symm.toLinearMap (m ⊗ₜ[R] n)))) = m ⊗ₜ[R] n
  rw [ProductFiltration.coordinate_injection_same, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  simp only [LinearEquiv.apply_symm_apply]

end exteriorPower
