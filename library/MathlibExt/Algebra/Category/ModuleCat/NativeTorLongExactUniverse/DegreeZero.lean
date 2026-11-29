/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TorBalancedNaturality
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor

/-!
# Degree-zero Tor and preservation of finite colimits

Tensor right exactness gives the degree-zero comparison and its naturality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace ModuleCat.UniverseTensor

universe u v
variable (R : Type u) [CommRing R]

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. For any coefficient M, the functor N↦M⊗_R N preserves finite
colimits. It sends a short exact sequence to an exact right-end sequence and preserves its
epimorphic quotient map, by tensor right exactness. -/
theorem nativeTensorLeft_preservesFiniteColimits (M : ModuleCat.{max u v} R) :
    PreservesFiniteColimits ((tensoringLeft (ModuleCat.{max u v} R)).obj M) := by
  exact ModuleCat.projectiveCoefficientTensor_preservesFiniteColimits.{u, max u v, v} R M

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. For M,N in W, the canonical comparison is Tor_0^R(M,N)≅M⊗_R N. It is
the degree-zero left-derived comparison for the right-exact functor M⊗_R(-), so the target is
the tensor product of the given module carriers. -/
def nativeTorZeroIso (M N : ModuleCat.{max u v} R) :
    (((Tor (ModuleCat.{max u v} R) 0).obj M).obj N) ≅
      ModuleCat.of R (M ⊗[R] N) := by
  let F := (tensoringLeft (ModuleCat.{max u v} R)).obj M
  letI : PreservesFiniteColimits F := nativeTensorLeft_preservesFiniteColimits R M
  exact F.leftDerivedZeroIsoSelf.app N

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. For fixed M and a map f:N→N′, let e_N:Tor_0^R(M,N)≅M⊗_R N and e_{N′}
be the zero-degree comparisons. Then Tor_0^R(id_M,f)≫e_{N′}.hom=e_N.hom≫(id_M⊗f). The equation
compares the same resolved-coefficient map on Tor and tensor product. -/
@[reassoc]
theorem nativeTorZeroIso_hom_naturality_resolved (M : ModuleCat.{max u v} R)
    {N N' : ModuleCat.{max u v} R} (f : N ⟶ N') :
    ((Tor (ModuleCat.{max u v} R) 0).obj M).map f ≫
        (nativeTorZeroIso R M N').hom =
      (nativeTorZeroIso R M N).hom ≫ ModuleCat.ofHom (f.hom.lTensor M) := by
  let F := (tensoringLeft (ModuleCat.{max u v} R)).obj M
  let : PreservesFiniteColimits F := nativeTensorLeft_preservesFiniteColimits R M
  exact F.leftDerivedZeroIsoSelf.hom.naturality f

end ModuleCat.UniverseTensor
