/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelNaturality
public import Mathlib.Algebra.Homology.Additive

/-!
# The degree-two wedge-kernel short-complex functor

The tensor-square, exterior-square and wedge-kernel maps form a functor
from modules to short complexes. It preserves zero morphisms, so
prolongation applies it to arbitrary homological complex shapes.
Its degree-two tensor action is quadratic; no additive-functor instance
is asserted here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]

private theorem exterior_two_zero_map
    {M N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    map 2 (0 : M →ₗ[R] N) = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change map 2 (0 : M →ₗ[R] N) (ιMulti R 2 v) = 0
  rw [map_apply_ιMulti]
  exact (ιMulti R 2 (M := N)).map_eq_zero_of_eq (fun _ : Fin 2 => (0 : N)) rfl
    (by decide : (0 : Fin 2) ≠ 1)

/-- The canonical wedge-kernel maps form a functor of short complexes.

\(M\mapsto(\ker\mu_M\to M\otimes M\to\wedge^2M)\).

Source: derived here. -/
def twoTensorKernelFunctor :
    ModuleCat.{uM} R ⥤ ShortComplex (ModuleCat.{max uR uM} R) where
  obj M := twoTensorKernelComplex R M
  map f := twoTensorKernelComplexMap R f.hom
  map_id M := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro d
      apply ULift.ext
      change twoTensorWedgeKernelMap R (LinearMap.id : M →ₗ[R] M) d.down = d.down
      exact LinearMap.congr_fun (twoTensorWedgeKernelMap_id R) d.down
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      apply ULift.ext
      change TensorProduct.map (LinearMap.id : M →ₗ[R] M) LinearMap.id t.down = t.down
      rw [TensorProduct.map_id]
      rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply ULift.ext
      change map 2 (LinearMap.id : M →ₗ[R] M) a.down = a.down
      rw [map_id]
      rfl
  map_comp f g := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro d
      apply ULift.ext
      change twoTensorWedgeKernelMap R (g.hom.comp f.hom) d.down =
        twoTensorWedgeKernelMap R g.hom (twoTensorWedgeKernelMap R f.hom d.down)
      exact LinearMap.congr_fun (twoTensorWedgeKernelMap_comp R f.hom g.hom) d.down
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      apply ULift.ext
      change TensorProduct.map (g.hom.comp f.hom) (g.hom.comp f.hom) t.down =
        TensorProduct.map g.hom g.hom (TensorProduct.map f.hom f.hom t.down)
      rw [TensorProduct.map_comp]
      rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply ULift.ext
      change map 2 (g.hom.comp f.hom) a.down = map 2 g.hom (map 2 f.hom a.down)
      rw [map_comp]
      rfl

/-- The degree-two kernel functor preserves zero morphisms.

\(K(0_{M,N})=0_{K(M),K(N)}\).

Source: derived here. -/
instance twoTensorKernelFunctor_preservesZeroMorphisms :
    (twoTensorKernelFunctor R).PreservesZeroMorphisms where
  map_zero M N := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro d
      apply ULift.ext
      apply Subtype.ext
      change TensorProduct.map (0 : M →ₗ[R] N) (0 : M →ₗ[R] N) d.down = 0
      rw [TensorProduct.map_zero_left]
      rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      apply ULift.ext
      change TensorProduct.map (0 : M →ₗ[R] N) (0 : M →ₗ[R] N) t.down = 0
      rw [TensorProduct.map_zero_left]
      rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply ULift.ext
      change map 2 (0 : M →ₗ[R] N) a.down = 0
      rw [exterior_two_zero_map]
      rfl

end exteriorPower
