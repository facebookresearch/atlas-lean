/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Products of images of shifted endomorphisms

A functor `G` commuting with shifts sends a morphism `U ⟶ U⟦j⟧` to a morphism `V ⟶ V⟦j⟧`, for
each isomorphism `G.obj U ≅ V` (`pullCls`). Given two such linear functors with a common target
whose shift functors are linear, and identifications of both image objects with `V`, the products of
the images define a linear map on a finite sum of tensor products (`cupMap`). For inverse images of
the constant sheaf along the two projections of a product of spaces, it is the Künneth map.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory
open scoped TensorProduct

/-- A functor `G` commuting with shifts is compatible with the composition of shifts. For integers
with `j + i = n` and a morphism `b` from `P` to `Q⟦j⟧`, the image of the shift of `b` by `i`, seen
as a morphism to `Q⟦n⟧`, is the shift by `i` of the image of `b`, up to the commutation isomorphisms
of `G`. -/
theorem commShiftIso_inv_comp_map_comp_hom {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] {P Q : C} {i j n : ℤ}
    (h : j + i = n) (b : P ⟶ Q⟦j⟧) :
    (G.commShiftIso i).inv.app P ≫ G.map (b⟦i⟧' ≫ (shiftFunctorAdd' C j i n h).inv.app Q) ≫
      (G.commShiftIso n).hom.app Q =
    (G.map b ≫ (G.commShiftIso j).hom.app Q)⟦i⟧' ≫
      (shiftFunctorAdd' D j i n h).inv.app (G.obj Q) := by
  have h1 : G.map (b⟦i⟧' ≫ (shiftFunctorAdd' C j i n h).inv.app Q) ≫
      G.map ((shiftFunctorAdd' C j i n h).hom.app Q) = G.map (b⟦i⟧') := by
    rw [← G.map_comp, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg G.map (Category.comp_id _)
  have h2 : (G.commShiftIso i).inv.app P ≫ G.map (b⟦i⟧') =
      (G.map b)⟦i⟧' ≫ (G.commShiftIso i).inv.app (Q⟦j⟧) :=
    ((G.commShiftIso i).inv.naturality b).symm
  rw [G.commShiftIso_add' h, Functor.CommShift.isoAdd'_hom_app, reassoc_of% h1,
    reassoc_of% h2, Iso.inv_hom_id_app_assoc, Functor.map_comp, Category.assoc]

/-- A finite sum of linear maps, each depending on one coordinate, on a vector with one nonzero
coordinate. -/
theorem sum_comp_proj_single {R ι N : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    {M L : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, AddCommMonoid (L i)]
    [∀ i, Module R (L i)] [AddCommMonoid N] [Module R N] (g : ∀ i, L i →ₗ[R] N)
    (f : ∀ i, M i →ₗ[R] L i) (i : ι) (x : M i) :
    (∑ j, g j ∘ₗ f j ∘ₗ LinearMap.proj j) (Pi.single i x) = g i (f i x) := by
  rw [LinearMap.sum_apply]
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj,
      map_zero, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]

section PullCls

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D)
  [G.CommShift ℤ] {U : C} {V : D} (v : G.obj U ≅ V) (j : ℤ)

/-- The image under `G` of a morphism `U ⟶ U⟦j⟧`, transported to `V` along an isomorphism
`G.obj U ≅ V`. -/
def pullCls (b : U ⟶ U⟦j⟧) : V ⟶ V⟦j⟧ :=
  v.inv ≫ G.map b ≫ (G.commShiftIso j).hom.app U ≫ v.hom⟦j⟧'

variable [Preadditive C] [Preadditive D]

/-- The transport of shifted morphisms along an additive functor commuting with shifts is additive.
-/
theorem pullCls_add [G.Additive] (b b' : U ⟶ U⟦j⟧) :
    pullCls G v j (b + b') = pullCls G v j b + pullCls G v j b' := by
  simp only [pullCls, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The transport of shifted morphisms along a linear functor commuting with shifts is compatible
with scalars. -/
theorem pullCls_smul {R : Type*} [Semiring R] [Linear R C] [Linear R D] [G.Linear R] (c : R)
    (b : U ⟶ U⟦j⟧) : pullCls G v j (c • b) = c • pullCls G v j b := by
  simp only [pullCls, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end PullCls

section CupMap

variable (R : Type*) [CommRing R] {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  [Linear R C₁] [Linear R C₂] [Linear R D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R]
  (G₁ : C₁ ⥤ D) [G₁.CommShift ℤ] [G₁.Additive] [G₁.Linear R]
  (G₂ : C₂ ⥤ D) [G₂.CommShift ℤ] [G₂.Additive] [G₂.Linear R]
  {U₁ : C₁} {U₂ : C₂} {V : D} (v₁ : G₁.obj U₁ ≅ V) (v₂ : G₂.obj U₂ ≅ V)

/-- Let `G₁` and `G₂` be linear functors commuting with shifts, with a common target whose shift
functors are linear, and identify `G₁.obj U₁` and `G₂.obj U₂` with `V`. This is the linear map on
the tensor product sending `a ⊗ b`, with `a : U₁ ⟶ U₁⟦i⟧` and `b : U₂ ⟶ U₂⟦j⟧`, to the product of
the images of `a` and `b`. -/
def cupPair {i j n : ℤ} (h : j + i = n) :
    (U₁ ⟶ U₁⟦i⟧) ⊗[R] (U₂ ⟶ U₂⟦j⟧) →ₗ[R] (V ⟶ V⟦n⟧) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun a b => ShiftedHom.comp (pullCls G₁ v₁ i a) (pullCls G₂ v₂ j b) h)
    (fun a a' b => by rw [pullCls_add, ShiftedHom.add_comp])
    (fun c a b => by rw [pullCls_smul, ShiftedHom.smul_comp])
    (fun a b b' => by rw [pullCls_add, ShiftedHom.comp_add])
    (fun c a b => by rw [pullCls_smul, ShiftedHom.comp_smul]))

/-- Let `G₁` and `G₂` be linear functors commuting with shifts, with a common target whose shift
functors are linear, and identify `G₁.obj U₁` and `G₂.obj U₂` with `V`. This is the linear map on
families of tensors indexed by `i ≤ d` given by the sum over `i` of the maps sending `a ⊗ b`, with
`a : U₁ ⟶ U₁⟦i⟧` and `b : U₂ ⟶ U₂⟦n - i⟧`, to the product of the images of `a` and `b`. -/
def cupMap (d : ℕ) (n : ℤ) :
    (∀ i : Fin (d + 1), (U₁ ⟶ U₁⟦((i : ℕ) : ℤ)⟧) ⊗[R] (U₂ ⟶ U₂⟦n - ((i : ℕ) : ℤ)⟧)) →ₗ[R]
      (V ⟶ V⟦n⟧) :=
  ∑ i : Fin (d + 1),
    LinearMap.id ∘ₗ cupPair R G₁ G₂ v₁ v₂ (sub_add_cancel n ((i : ℕ) : ℤ)) ∘ₗ LinearMap.proj i

/-- The cup product map sends `a ⊗ b`, placed at the index `i`, to the product of the images of `a`
and `b`. -/
theorem cupMap_single (d : ℕ) (n : ℤ) (i : Fin (d + 1)) (a : U₁ ⟶ U₁⟦((i : ℕ) : ℤ)⟧)
    (b : U₂ ⟶ U₂⟦n - ((i : ℕ) : ℤ)⟧) :
    cupMap R G₁ G₂ v₁ v₂ d n (Pi.single i (a ⊗ₜ b)) =
      ShiftedHom.comp (pullCls G₁ v₁ _ a) (pullCls G₂ v₂ _ b) (sub_add_cancel n _) :=
  sum_comp_proj_single (fun _ => LinearMap.id)
    (fun j : Fin (d + 1) => cupPair R G₁ G₂ v₁ v₂ (sub_add_cancel n ((j : ℕ) : ℤ))) i (a ⊗ₜ b)

end CupMap

end MathlibExt.AlgebraicGeometry.BettiKunneth
