/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Words
public import MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Homogeneous generators of a balanced cochain tensor

For cochain complexes over a commutative ring, fix cochain maps `X ⊗ S ⟶ X` and
`S ⊗ Y ⟶ Y`. A family of bilinear maps in a fixed total degree descends through the
coequalizer if it agrees on both actions on every homogeneous triple of that degree.
If the families in all degrees also respect the tensor differential, they induce a
cochain map.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open HomologicalComplex
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
  (tensor_ext tensorLift tensorLift_apply tensor_assoc tensor_d)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming pair → tensorBilin
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming tensor_map → tensorMap_apply

universe u

variable {k : Type u} [CommRing k] {X Y Z S : Cochains k} {P : ModuleCat.{u} k}
    {p q r i j t : ℤ}

namespace Balanced

variable (R : X ⊗ S ⟶ X) (L : S ⊗ Y ⟶ Y)

/-- The coequalizer of the right and left chain actions, with the associator
included in the second arrow. -/
abbrev obj : Cochains k := coequalizer (R ⊗ₘ 𝟙 Y) ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L))

/-- Projection from the total tensor to the coequalizer of the two actions. -/
abbrev quotient : X ⊗ Y ⟶ obj R L :=
  coequalizer.π (R ⊗ₘ 𝟙 Y) ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L))

/-- Homogeneous generators of the coequalizer in degree `j = p + q`. -/
def pair (h : p + q = j) : X.X p →ₗ[k] Y.X q →ₗ[k] (obj R L).X j :=
  (tensorBilin X Y h).compr₂ ((quotient R L).f j).hom

/-- For right and left chain actions and homogeneous inputs of degrees `p,q,r` with
`p+q = i`, `q+r = j` and `i+r = t`, acting on either factor gives the same balanced
generator in total degree `t`. -/
theorem pair_balance (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : X.X p) (a : S.X q) (y : Y.X r) :
    pair R L w (R.f i (tensorElement X S h x a)) y =
      pair R L (show p + j = t by omega) x (L.f j (tensorElement S Y e a y)) := by
  have he := coequalizer.condition (R ⊗ₘ 𝟙 Y) ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L))
  have hx := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he t)
    (tensorElement (X ⊗ S) Y w (tensorElement X S h x a) y)
  simp only [comp_f, ModuleCat.comp_apply, tensorMap_apply, tensor_assoc h e w, id_f,
    ModuleCat.id_apply] at hx
  exact hx

/-- For right and left chain actions and `p+q = j`, the differential of a balanced generator of
bidegree `(p,q)` is the sum of the two differentiated pairs with sign `(-1)^p` on the second. -/
theorem d_pair (h : p + q = j) (x : X.X p) (y : Y.X q) :
    (obj R L).d j (j + 1) (pair R L h x y) =
      pair R L (show p + 1 + q = j + 1 by omega) (X.d p (p + 1) x) y +
        p.negOnePow • pair R L (show p + (q + 1) = j + 1 by omega) x (Y.d q (q + 1) y) := by
  have he := ConcreteCategory.congr_hom ((quotient R L).comm j (j + 1)) (tensorElement X Y h x y)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensor_d h rfl, map_add, map_zsmul_unit] at he
  exact he

/-- Equality of module maps out of a single degree of the coequalizer can be
tested on all homogeneous generators of that total degree. -/
theorem hom_ext {f g : (obj R L).X j ⟶ P}
    (h : ∀ (p q) (e : p + q = j) (x : X.X p) (y : Y.X q),
      f (pair R L e x y) = g (pair R L e x y)) : f = g := by
  apply (cancel_epi ((eval _ (ComplexShape.up ℤ) j).map (quotient R L))).mp
  exact tensor_ext h

/-- A family of bilinear maps in total degree `t` agrees on both actions for
every homogeneous triple of that total degree. -/
def IsBalanced (t : ℤ) (b : ∀ p q : ℤ, p + q = t → X.X p →ₗ[k] Y.X q →ₗ[k] P) : Prop :=
  ∀ {p q r i j : ℤ} (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : X.X p) (a : S.X q) (y : Y.X r),
    b i r w (R.f i (tensorElement X S h x a)) y =
      b p j (by omega) x (L.f j (tensorElement S Y e a y))

variable (b : ∀ p q : ℤ, p + q = t → X.X p →ₗ[k] Y.X q →ₗ[k] P)

/-- A balanced family in degree `t` induces a map out of the total tensor that equalizes
the two action maps in that degree. -/
theorem equalizes (hb : IsBalanced R L t b) :
    (R ⊗ₘ 𝟙 Y).f t ≫ tensorLift X Y b =
      ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L)).f t ≫ tensorLift X Y b := by
  apply mapBifunctor₁₂.hom_ext
  intro p q r h
  have h' : p + q + r = t := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight X S Y p q r (p + q) t rfl h']
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x a y
  change tensorLift X Y b ((R ⊗ₘ 𝟙 Y).f t
      (tensorElement (X ⊗ S) Y h' (tensorElement X S rfl x a) y)) =
    tensorLift X Y b ((𝟙 X ⊗ₘ L).f t ((α_ X S Y).hom.f t
      (tensorElement (X ⊗ S) Y h' (tensorElement X S rfl x a) y)))
  rw [tensor_assoc rfl rfl h', tensorMap_apply, tensorMap_apply,
    tensorLift_apply, tensorLift_apply]
  exact hb rfl rfl h' x a y

/-- Descent of a balanced family of bilinear maps through the coequalizer in
a single total degree. -/
def desc (hb : IsBalanced R L t b) : (obj R L).X t ⟶ P :=
  (PreservesCoequalizer.iso (eval _ (ComplexShape.up ℤ) t)
    (R ⊗ₘ 𝟙 Y) ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L))).inv ≫
      coequalizer.desc (tensorLift X Y b) (equalizes R L b hb)

/-- For a family of bilinear maps balanced in total degree `t`, the descended map sends each
generator of bidegree `(p,q)` with `p+q = t` to the prescribed value. -/
theorem desc_pair (hb : IsBalanced R L t b) (e : p + q = t) (x : X.X p) (y : Y.X q) :
    desc R L b hb (pair R L e x y) = b p q e x y := by
  have he : (quotient R L).f t ≫ desc R L b hb = tensorLift X Y b :=
    map_π_preserves_coequalizer_inv_desc (eval _ (ComplexShape.up ℤ) t)
      (R ⊗ₘ 𝟙 Y) ((α_ X S Y).hom ≫ (𝟙 X ⊗ₘ L)) _ (equalizes R L b hb)
  exact (ConcreteCategory.congr_hom he (tensorElement X Y e x y)).trans (tensorLift_apply b e x y)

/-- A homogeneous bilinear pairing between cochain terms satisfying the tensor
differential formula and balancing in every degree. -/
structure Pairing (Z : Cochains k) where
  /-- Components on homogeneous generators. -/
  map : ∀ {p q j : ℤ}, p + q = j → X.X p →ₗ[k] Y.X q →ₗ[k] Z.X j
  /-- The two actions give identical values. -/
  balance : ∀ t, IsBalanced R L t (fun _ _ h => map h)
  /-- Compatibility with both differentials, with the sign of the first degree. -/
  comm : ∀ {p q j : ℤ} (h : p + q = j) (x : X.X p) (y : Y.X q),
    Z.d j (j + 1) (map h x y) =
      map (show p + 1 + q = j + 1 by omega) (X.d p (p + 1) x) y +
        p.negOnePow • map (show p + (q + 1) = j + 1 by omega) x (Y.d q (q + 1) y)

variable {R L}

/-- The chain map on the balanced tensor induced by a balanced chain pairing. -/
def Pairing.lift (b : Pairing R L Z) : obj R L ⟶ Z :=
  CochainComplex.ofHom (fun t => desc R L _ (b.balance t)) (by
    intro t
    apply hom_ext R L
    intro p q h x y
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, desc_pair, d_pair, map_add, map_zsmul_unit,
      desc_pair, desc_pair]
    exact b.comm h x y)

/-- For a balanced chain pairing and `p+q = j`, the induced cochain map in degree `j` takes
every generator in bidegree `(p,q)` to the pairing of its inputs. -/
theorem Pairing.lift_pair (b : Pairing R L Z) (h : p + q = j) (x : X.X p) (y : Y.X q) :
    b.lift.f j (pair R L h x y) = b.map h x y :=
  desc_pair R L _ (b.balance j) h x y

end Balanced

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
