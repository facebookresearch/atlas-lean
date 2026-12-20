/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairNaturality
public import MathlibExt.Algebra.Homology.ExteriorDiskPairDerivedObstruction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Tactic.Ring

/-!
# The scalar disk-pair homology and its two scalar actions

For the pair of ring modules, the computed degree-one homology is the ring
itself. The mixed unit class is read as one. Multiplying the first and
second disk factors by `a` and `b` induces multiplication by `ab` in this
homology coordinate. Over a nonzero ring this gives a detected obstruction
to homotopy and quasi-isomorphism preservation by degreewise exterior square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R]

local notation "A" => ModuleCat.of R R
local notation "E" => exteriorDiskPair R A A

/-- The scalar disk-pair homology is the ring module by the mixed computation and tensor unitor.

\(H_1(E(K(R,R)))\cong R\).

Source: derived here. -/
def exteriorDiskPairScalarHomologyIso : E.homology 1 ≅ A :=
  (exteriorDiskPairHomologyIso R A A).trans
    ((ULift.moduleEquiv : ULift.{uR} (R ⊗[R] R) ≃ₗ[R] R ⊗[R] R).trans
      (TensorProduct.lid R R)).toModuleIso

/-- The mixed unit class is the class of the first and second coordinate word.

\(g=I_{11}(1\otimes1)\).

Source: derived here. -/
def exteriorDiskPairScalarClass : E.homology 1 :=
  exteriorDiskPairHomologySection R A A (ULift.up ((1 : R) ⊗ₜ[R] (1 : R)))

/-- The computed scalar homology coordinate reads the mixed unit class as one.

\(P(g)=1\).

Source: derived here. -/
theorem exteriorDiskPairScalarClass_readout :
    (exteriorDiskPairScalarHomologyIso R).hom (exteriorDiskPairScalarClass R) = 1 := by
  have h := congrArg (fun f => f (ULift.up ((1 : R) ⊗ₜ[R] (1 : R))))
    (exteriorDiskPairHomologyRetraction_section R A A)
  change exteriorDiskPairHomologyRetraction R A A (exteriorDiskPairScalarClass R) =
    ULift.up ((1 : R) ⊗ₜ[R] (1 : R)) at h
  change TensorProduct.lid R R
    (ULift.down (exteriorDiskPairHomologyRetraction R A A (exteriorDiskPairScalarClass R))) = 1
  rw [h, TensorProduct.lid_tmul, one_smul]

section NonzeroRing

variable [Nontrivial R]

/-- The mixed unit class is nonzero over a nonzero coefficient ring.

\(g\ne0\).

Source: derived here. -/
theorem exteriorDiskPairScalarClass_ne_zero : exteriorDiskPairScalarClass R ≠ 0 := by
  intro h
  have hr := exteriorDiskPairScalarClass_readout R
  rw [h, map_zero] at hr
  exact zero_ne_one hr

/-- The identity on scalar exterior degree-one homology is nonzero.

\(\mathrm{id}_{H_1(E)}\ne0\).

Source: derived here. -/
theorem exteriorDiskPairScalar_homology_identity_ne_zero : 𝟙 (E.homology 1) ≠ 0 := by
  intro h
  have hg := congrArg (fun f => f (exteriorDiskPairScalarClass R)) h
  change exteriorDiskPairScalarClass R = 0 at hg
  exact exteriorDiskPairScalarClass_ne_zero R hg

/-- The scalar degreewise exterior disk pair cannot be contracted.

\(\neg(\mathrm{id}_E\simeq0)\).

Source: derived here. -/
theorem exteriorDiskPairScalar_not_contractible : ¬Nonempty (Homotopy (𝟙 E) 0) := by
  rintro ⟨h⟩
  have hr := h.homologyMap_eq 1
  have hz : 𝟙 (E.homology 1) = 0 := by
    simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using hr
  exact exteriorDiskPairScalar_homology_identity_ne_zero R hz

end NonzeroRing

/-- Scalar actions on the two ring factors give a chain map of the exterior disk pair.

\(E(a,b)=\Lambda^2_{\mathrm{diag}}K(a,b)\).

Source: derived here. -/
def exteriorDiskPairScalarMap (a b : R) : E ⟶ E :=
  exteriorDiskPairMap R (ModuleCat.ofHom (a • (LinearMap.id : R →ₗ[R] R)))
    (ModuleCat.ofHom (b • (LinearMap.id : R →ₗ[R] R)))

/-- The induced map multiplies the scalar homology coordinate by the product of the two actions.

\(P H_1(E(a,b))=m_{ab}P\).

Source: derived here. -/
theorem exteriorDiskPairScalarMap_homology (a b : R) :
    HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫
        (exteriorDiskPairScalarHomologyIso R).hom =
      (exteriorDiskPairScalarHomologyIso R).hom ≫
        ModuleCat.ofHom ((a * b) • (LinearMap.id : R →ₗ[R] R)) := by
  let p : diskPairMixedModule R A A ⟶ A :=
    ModuleCat.ofHom ((TensorProduct.lid R R).toLinearMap.comp ULift.moduleEquiv.toLinearMap)
  have hp : diskPairMixedModuleMap R
      (ModuleCat.ofHom (a • (LinearMap.id : R →ₗ[R] R)))
      (ModuleCat.ofHom (b • (LinearMap.id : R →ₗ[R] R))) ≫ p =
        p ≫ ModuleCat.ofHom ((a * b) • (LinearMap.id : R →ₗ[R] R)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change TensorProduct.lid R R
        (TensorProduct.map (a • (LinearMap.id : R →ₗ[R] R))
          (b • (LinearMap.id : R →ₗ[R] R)) z.down) =
      (a * b) * TensorProduct.lid R R z.down
    refine TensorProduct.inductionOn z.down ?_ ?_
    · intro r s
      simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul]
      ring
    · intro u v hu hv
      simp only [map_add, hu, hv, mul_add]
  change HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫
      ((exteriorDiskPairHomologyIso R A A).hom ≫ p) =
    ((exteriorDiskPairHomologyIso R A A).hom ≫ p) ≫
      ModuleCat.ofHom ((a * b) • (LinearMap.id : R →ₗ[R] R))
  rw [← Category.assoc, exteriorDiskPairHomologyIso_naturality, Category.assoc, hp, Category.assoc]

end exteriorPower
