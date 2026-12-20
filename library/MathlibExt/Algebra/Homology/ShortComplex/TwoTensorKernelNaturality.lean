/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelHomotopy

/-!
# Naturality of the canonical wedge-kernel two-homotopy

An arbitrary module map induces its tensor-square map, exterior-square
map and native wedge-kernel restriction. These form a morphism of the
kernel short complexes. The symmetrization and unshuffle components of
the two-homotopy commute with this morphism, without choosing a basis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

namespace exteriorPower

open CategoryTheory
open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

/-- The tensor-square map restricts to the native wedge kernels.

\(K(f):\ker\mu_M\to\ker\mu_N\).

Source: derived here. -/
def twoTensorWedgeKernelMap (f : M →ₗ[R] N) :
    LinearMap.ker (twoTensorWedge R M) →ₗ[R] LinearMap.ker (twoTensorWedge R N) where
  toFun d := ⟨TensorProduct.map f f (d : M ⊗[R] M), by
    have h := LinearMap.congr_fun (twoTensorWedge_naturality R M f) (d : M ⊗[R] M)
    change map 2 f (twoTensorWedge R M (d : M ⊗[R] M)) =
      twoTensorWedge R N (TensorProduct.map f f d) at h
    have hd : twoTensorWedge R M (d : M ⊗[R] M) = 0 := d.property
    rw [hd, map_zero] at h
    exact h.symm⟩
  map_add' d e := by
    apply Subtype.ext
    change TensorProduct.map f f ((d : M ⊗[R] M) + e) =
      TensorProduct.map f f d + TensorProduct.map f f e
    rw [map_add]
  map_smul' r d := by
    apply Subtype.ext
    change TensorProduct.map f f (r • (d : M ⊗[R] M)) =
      r • TensorProduct.map f f d
    rw [map_smul]

/-- The underlying tensor value of the kernel map is the tensor-square map.

\(i_NK(f)(d)=(f\otimes f)i_M(d)\).

Source: derived here. -/
theorem twoTensorWedgeKernelMap_coe (f : M →ₗ[R] N)
    (d : LinearMap.ker (twoTensorWedge R M)) :
    (twoTensorWedgeKernelMap R f d : N ⊗[R] N) = TensorProduct.map f f d := rfl

/-- Native wedge-kernel restrictions preserve identity.

\(K(1_M)=1_{\ker\mu_M}\).

Source: derived here. -/
theorem twoTensorWedgeKernelMap_id :
    twoTensorWedgeKernelMap R (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply LinearMap.ext
  intro d
  apply Subtype.ext
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) LinearMap.id d = d
  rw [TensorProduct.map_id]
  rfl

/-- Native wedge-kernel restrictions preserve composition in its given order.

\(K(gf)=K(g)K(f)\).

Source: derived here. -/
theorem twoTensorWedgeKernelMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    twoTensorWedgeKernelMap R (g.comp f) =
      (twoTensorWedgeKernelMap R g).comp (twoTensorWedgeKernelMap R f) := by
  apply LinearMap.ext
  intro d
  apply Subtype.ext
  change TensorProduct.map (g.comp f) (g.comp f) d =
    TensorProduct.map g g (TensorProduct.map f f d)
  rw [TensorProduct.map_comp]
  rfl

/-- Canonical kernel symmetrization is natural under arbitrary module maps.

\(K(f)\sigma_M=\sigma_N(f\otimes f)\).

Source: derived here. -/
theorem twoTensorKernelSymmetrization_naturality (f : M →ₗ[R] N) :
    (twoTensorWedgeKernelMap R f).comp (twoTensorKernelSymmetrization R M) =
      (twoTensorKernelSymmetrization R N).comp (TensorProduct.map f f) := by
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  change TensorProduct.map f f (t + TensorProduct.comm R M M t) =
    TensorProduct.map f f t + TensorProduct.comm R N N (TensorProduct.map f f t)
  rw [map_add, TensorProduct.map_comm f f t]

section CommonUniverse

variable {A B : Type uM} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- A module map gives the actual morphism of wedge-kernel short complexes.

\(K_M\to K_N\), with components \(K(f),f\otimes f,\wedge^2f\).

Source: derived here. -/
def twoTensorKernelComplexMap (f : A →ₗ[R] B) :
    twoTensorKernelComplex R A ⟶ twoTensorKernelComplex R B where
  τ₁ := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((twoTensorWedgeKernelMap R f).comp ULift.moduleEquiv.toLinearMap)
  τ₂ := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((TensorProduct.map f f).comp ULift.moduleEquiv.toLinearMap)
  τ₃ := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((map 2 f).comp ULift.moduleEquiv.toLinearMap)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro d
    apply ULift.ext
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply ULift.ext
    change twoTensorWedge R B (TensorProduct.map f f t.down) =
      map 2 f (twoTensorWedge R A t.down)
    exact (LinearMap.congr_fun (twoTensorWedge_naturality R A f) t.down).symm

/-- The first homotopy component commutes with the induced short-complex morphism.

\(F_2(f)\sigma_N=\sigma_MF_1(f)\).

Source: derived here. -/
theorem kernelComplexMap_symmetrization (f : A →ₗ[R] B) :
    (twoTensorKernelComplexMap R f).τ₂ ≫ (twoTensorKernelHomotopy R B).h₁ =
      (twoTensorKernelHomotopy R A).h₁ ≫ (twoTensorKernelComplexMap R f).τ₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply ULift.ext
  change twoTensorKernelSymmetrization R B (TensorProduct.map f f t.down) =
    twoTensorWedgeKernelMap R f (twoTensorKernelSymmetrization R A t.down)
  exact (LinearMap.congr_fun (twoTensorKernelSymmetrization_naturality R f) t.down).symm

/-- The second homotopy component commutes with the induced short-complex morphism.

\(F_3(f)\delta_N=\delta_MF_2(f)\).

Source: derived here. -/
theorem kernelComplexMap_unshuffle (f : A →ₗ[R] B) :
    (twoTensorKernelComplexMap R f).τ₃ ≫ (twoTensorKernelHomotopy R B).h₂ =
      (twoTensorKernelHomotopy R A).h₂ ≫ (twoTensorKernelComplexMap R f).τ₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply ULift.ext
  change twoTensorUnshuffle R B (map 2 f a.down) =
    TensorProduct.map f f (twoTensorUnshuffle R A a.down)
  exact (LinearMap.congr_fun (twoTensorUnshuffle_naturality R A f) a.down).symm

end CommonUniverse

end exteriorPower
