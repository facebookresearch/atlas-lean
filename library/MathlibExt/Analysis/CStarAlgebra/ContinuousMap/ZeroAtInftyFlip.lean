/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.ContinuousMap.ZeroAtInfty

/-!
# Flipping continuous and vanishing-at-infinity function variables

For a compact space `Y`, continuous `Y`-families of `C₀(X,B)` functions are
canonically equivalent to `C₀(X,-)` functions valued in `C(Y,B)`.  The proof
uses the existing `C₀` exponential law and swaps the two domain coordinates.
-/

@[expose] public section

open scoped CStarAlgebra ZeroAtInfty

namespace ZeroAtInftyContinuousMap

noncomputable section

universe uX uY uA uB uC

/-- Let `Y` be a compact topological space. Let `B` be a topological semiring that is a complex
module in which multiplication by each fixed complex scalar is continuous, with a continuous star
operation that is an additive involution; a possibly nonunital complex C*-algebra is the special
case used by the function-space flip.

On a compact domain, ordinary continuous maps and continuous maps vanishing at infinity are
canonically star-algebra equivalent. -/
noncomputable def compactContinuousMapStarAlgEquiv
    (Y : Type uY) [TopologicalSpace Y] [CompactSpace Y]
    (B : Type uB) [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [IsTopologicalSemiring B]
    [Module ℂ B] [ContinuousConstSMul ℂ B] [StarAddMonoid B] [ContinuousStar B] :
    C(Y, B) ≃⋆ₐ[ℂ] C₀(Y, B) :=
  StarAlgEquiv.ofNonUnitalStarAlgHom
    { toFun := fun f => ContinuousMap.liftZeroAtInfty f
      map_zero' := by ext; rfl
      map_add' _ _ := by ext; rfl
      map_mul' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      map_star' _ := by ext; rfl }
    { toFun := fun f => f.toContinuousMap
      map_zero' := by ext; rfl
      map_add' _ _ := by ext; rfl
      map_mul' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      map_star' _ := by ext; rfl }
    (by ext f y; rfl)
    (by ext f y; rfl)

@[simp]
theorem compactContinuousMapStarAlgEquiv_apply
    (Y : Type uY) [TopologicalSpace Y] [CompactSpace Y]
    (B : Type uB) [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [IsTopologicalSemiring B]
    [Module ℂ B] [ContinuousConstSMul ℂ B] [StarAddMonoid B] [ContinuousStar B]
    (f : C(Y, B)) (y : Y) :
    compactContinuousMapStarAlgEquiv Y B f y = f y :=
  rfl

@[simp]
theorem compactContinuousMapStarAlgEquiv_symm_apply
    (Y : Type uY) [TopologicalSpace Y] [CompactSpace Y]
    (B : Type uB) [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [IsTopologicalSemiring B]
    [Module ℂ B] [ContinuousConstSMul ℂ B] [StarAddMonoid B] [ContinuousStar B]
    (f : C₀(Y, B)) (y : Y) :
    (compactContinuousMapStarAlgEquiv Y B).symm f y = f y :=
  rfl

/-- Let `X` be a topological space. Let `A`, `B` be possibly nonunital complex C*-algebras.

Pointwise postcomposition by a star-algebra equivalence gives a star-algebra equivalence of `C₀`
function algebras. -/
noncomputable def postcompStarAlgEquiv
    (X : Type uX) [TopologicalSpace X]
    {A : Type uA} {B : Type uB}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : C₀(X, A) ≃⋆ₐ[ℂ] C₀(X, B) :=
  StarAlgEquiv.ofNonUnitalStarAlgHom
    (nonUnitalStarAlgHom_postcomp e.toNonUnitalStarAlgHom)
    (nonUnitalStarAlgHom_postcomp e.symm.toNonUnitalStarAlgHom)
    (by
      apply NonUnitalStarAlgHom.ext
      intro f
      ext x
      exact e.symm_apply_apply (f x))
    (by
      apply NonUnitalStarAlgHom.ext
      intro f
      ext x
      exact e.apply_symm_apply (f x))

@[simp]
theorem postcompStarAlgEquiv_apply
    (X : Type uX) [TopologicalSpace X]
    {A : Type uA} {B : Type uB}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (f : C₀(X, A)) (x : X) :
    postcompStarAlgEquiv X e f x = e (f x) :=
  rfl

/-- Let `X` be a topological space. Let `A`, `B` be possibly nonunital complex C*-algebras.

Exact inverse action of coefficientwise postcomposition. -/
@[simp]
theorem postcompStarAlgEquiv_symm_apply
    (X : Type uX) [TopologicalSpace X]
    {A : Type uA} {B : Type uB}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (f : C₀(X, B)) (x : X) :
    (postcompStarAlgEquiv X e).symm f x = e.symm (f x) :=
  rfl

@[simp]
theorem postcompStarAlgEquiv_refl
    (X : Type uX) [TopologicalSpace X]
    (A : Type uA) [NonUnitalCStarAlgebra A] :
    postcompStarAlgEquiv X (StarAlgEquiv.refl ℂ A) =
      StarAlgEquiv.refl ℂ C₀(X, A) := by
  apply StarAlgEquiv.ext
  intro f
  ext x
  rfl

@[simp]
theorem postcompStarAlgEquiv_symm
    (X : Type uX) [TopologicalSpace X]
    {A : Type uA} {B : Type uB}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) :
    postcompStarAlgEquiv X e.symm =
      (postcompStarAlgEquiv X e).symm := by
  apply StarAlgEquiv.ext
  intro f
  ext x
  rfl

@[simp]
theorem postcompStarAlgEquiv_trans
    (X : Type uX) [TopologicalSpace X]
    {A : Type uA} {B : Type uB} {C : Type uC}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C]
    (e : A ≃⋆ₐ[ℂ] B) (f : B ≃⋆ₐ[ℂ] C) :
    postcompStarAlgEquiv X (e.trans f) =
      (postcompStarAlgEquiv X e).trans (postcompStarAlgEquiv X f) := by
  apply StarAlgEquiv.ext
  intro g
  ext x
  rfl

/-- Let `X` be a T₁ space, let `Y` be a compact T₁ space, and let `B` be a possibly nonunital
complex C*-algebra. Both iterated function spaces use their supremum norms.

Flip a vanishing-at-infinity variable and a compact continuous variable. The forward map sends
`G` to `fun y x => G x y`. -/
noncomputable def continuousMapFlipStarAlgEquiv
    {X : Type uX} {Y : Type uY} {B : Type uB}
    [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    [NonUnitalCStarAlgebra B] :
    C₀(X, C(Y, B)) ≃⋆ₐ[ℂ] C(Y, C₀(X, B)) :=
  (((postcompStarAlgEquiv X (compactContinuousMapStarAlgEquiv Y B)).trans
      (uncurryStarAlgEquiv (X := X) (Y := Y) (A := B))).trans
      (starAlgEquivPrecomp (A := B) (Homeomorph.prodComm Y X))).trans
      (uncurryStarAlgEquiv (X := Y) (Y := X) (A := B)).symm |>.trans
      (compactContinuousMapStarAlgEquiv Y C₀(X, B)).symm

/-- Let `X` be a T₁ space, let `Y` be a compact T₁ space, and let `B` be a possibly nonunital
complex C*-algebra. Both iterated function spaces use their supremum norms.

Exact pointwise action of the function-space flip. -/
@[simp]
theorem continuousMapFlipStarAlgEquiv_apply
    {X : Type uX} {Y : Type uY} {B : Type uB}
    [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    [NonUnitalCStarAlgebra B]
    (G : C₀(X, C(Y, B))) (y : Y) (x : X) :
    continuousMapFlipStarAlgEquiv G y x = G x y := by
  rfl

end

end ZeroAtInftyContinuousMap
