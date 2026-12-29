/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Balanced
public import MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence

/-!
# Transport of the relative pairing

For cochains over a commutative ring, a cochain isomorphism respecting the right
actions induces an isomorphism of balanced tensors for a fixed left action. Given a
derived tensor model at an object of a DG category, apply this to a cofibrant module
and an equivariant identification of the first factor of its tensor square to
transport a balanced chain pairing to the square.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_ext tensor_braid)
open HomologicalComplex.Hom (isoApp)

universe u

variable {k : Type u} [CommRing k] {X Y Z W S : Cochains k}
    {p q r i j : ℤ}

namespace Balanced

variable {R : X ⊗ S ⟶ X} {R' : W ⊗ S ⟶ W} (L : S ⊗ Y ⟶ Y)

/-- A cochain map commutes with two right actions on all homogeneous inputs. -/
def RightLinear (R : X ⊗ S ⟶ X) (R' : W ⊗ S ⟶ W) (f : X ⟶ W) : Prop :=
  ∀ {p q j : ℤ} (h : p + q = j) (x : X.X p) (a : S.X q),
    f.f j (R.f j (tensorElement X S h x a)) = R'.f j (tensorElement W S h (f.f p x) a)

/-- An equivariant cochain map on the first input induces a chain pairing with
values in the balanced tensor for the new right action. -/
private def changePairing (f : X ⟶ W) (hf : RightLinear R R' f) :
    Pairing R L (obj R' L) where
  map {p _ _} h := (pair R' L h).comp (f.f p).hom
  balance := by
    intro t p q r i j h e w x a y
    change pair R' L w (f.f i (R.f i (tensorElement X S h x a))) y =
      pair R' L _ (f.f p x) (L.f j (tensorElement S Y e a y))
    rw [hf h]
    exact pair_balance R' L h e w _ _ _
  comm {p q j} h x y := by
    have he := ConcreteCategory.congr_hom (f.comm p (p + 1)) x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at he
    change (obj R' L).d j _ (pair R' L h (f.f p x) y) = _
    rw [d_pair, he]
    rfl

/-- The balanced tensor map induced by a cochain map respecting the right actions. -/
@[no_expose] def mapLeft (f : X ⟶ W) (hf : RightLinear R R' f) : obj R L ⟶ obj R' L :=
  (changePairing L f hf).lift

/-- Fix the left action on the second factor. A cochain map intertwining the right actions on
the first factors induces a map sending each balanced generator of bidegree `(p,q)` with
`p+q = j` to the pair with its first entry mapped. -/
theorem mapLeft_pair (f : X ⟶ W) (hf : RightLinear R R' f) (h : p + q = j)
    (x : X.X p) (y : Y.X q) :
    (mapLeft L f hf).f j (pair R L h x y) = pair R' L h (f.f p x) y :=
  (changePairing L f hf).lift_pair h x y

private lemma inverse_linear (e : X ≅ W) (he : RightLinear R R' e.hom) :
    RightLinear R' R e.inv := by
  intro p q j h x a
  have hx := he h (e.inv.f p x) a
  erw [(isoApp e p).inv_hom_id_apply x] at hx
  erw [← hx, (isoApp e j).hom_inv_id_apply]

private lemma mapLeft_cancel (e : X ≅ W) (he : RightLinear R R' e.hom)
    (hi : RightLinear R' R e.inv) :
    mapLeft L e.hom he ≫ mapLeft L e.inv hi = 𝟙 _ := by
  ext1 i
  apply hom_ext R L
  intro p q h x y
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, mapLeft_pair, mapLeft_pair]
  erw [(isoApp e p).hom_inv_id_apply]
  rfl

/-- An equivariant cochain isomorphism of first factors induces an isomorphism
of the balanced coequalizers. -/
@[no_expose] def isoLeft (e : X ≅ W) (he : RightLinear R R' e.hom) : obj R L ≅ obj R' L :=
  let hi : RightLinear R' R e.inv := inverse_linear e he
  ⟨mapLeft L e.hom he, mapLeft L e.inv hi, mapLeft_cancel L e he hi,
    mapLeft_cancel L e.symm hi he⟩

/-- Fix the left action on the second factor. For a cochain isomorphism intertwining the right
actions on the first factors, the forward map of the induced isomorphism on balanced tensors is
induced by the forward map on first factors. -/
theorem isoLeft_hom (e : X ≅ W) (he : RightLinear R R' e.hom) :
    (isoLeft L e he).hom = mapLeft L e.hom he := by
  unfold isoLeft
  rfl

end Balanced

section Native

variable {C : DGCat k} {o : C} (T : DerivedTensorModel C o) (M : DGDerivedModules k C)
    (e : value C o M.obj ≅ W) {R : W ⊗ (coefficientAlgebra C o).X ⟶ W}
    (he : Balanced.RightLinear (rightAction C o (T.action M.obj)) R e.hom)
    (b : Balanced.Pairing R (T.action M.obj).map Z)

/-- Given a derived tensor model at an object of a DG category and a cofibrant module,
transport a balanced chain pairing to the derived tensor square using the native comparison and
an equivariant cochain isomorphism `e` on the first factor. -/
def nativeTransport : value C o (T.functor.obj (M, M)).obj ⟶ Z :=
  (T.value M M).comparison.hom ≫
    (Balanced.isoLeft (T.action M.obj).map e he).hom ≫ b.lift

/-- For a cofibrant module in a derived tensor model, transport a balanced chain pairing by an
equivariant first-factor isomorphism `e`. After projection to the native balanced tensor and
inverse comparison, transport on a generator of bidegree `(p,q)` with `p+q = j` applies `e` to
the first input before pairing. -/
theorem nativeTransport_pure (h : p + q = j) (x : (value C o M.obj).X p)
    (y : (value C o M.obj).X q) :
    (quotientMap C o (T.action M.obj) (T.action M.obj) ≫ (T.value M M).comparison.inv ≫
      nativeTransport T M e he b).f j (tensorElement _ _ h x y) =
        b.map h (e.hom.f p x) y := by
  rw [nativeTransport, Iso.inv_hom_id_assoc, Balanced.isoLeft_hom]
  change b.lift.f j ((Balanced.mapLeft _ e.hom he).f j
    (Balanced.pair _ _ h x y)) = _
  rw [Balanced.mapLeft_pair, Balanced.Pairing.lift_pair]

open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels

variable {unit : DGDerivedModules k C} {unit_eq : unit.obj = regularModule C o}
    (B : CoherenceModel C o T unit unit_eq)

/-- For a cofibrant module in a derived tensor model with regular unit and coherence model,
transport a balanced chain pairing via an equivariant first-factor isomorphism. If on every
homogeneous pair the switched value times the Koszul sign equals the image of the original
value under a cochain map `τ`, transport intertwines the tensor symmetry with `τ`. -/
theorem nativeTransport_symmetry (τ : Z ⟶ Z)
    (hs : ∀ {p q j : ℤ} (h : p + q = j) (x : (value C o M.obj).X p)
      (y : (value C o M.obj).X q),
      (p * q).negOnePow • b.map (show q + p = j by omega) (e.hom.f q y) x =
        τ.f j (b.map h (e.hom.f p x) y)) :
    moduleComponent (B.symmetry M M).hom (op o) ≫ nativeTransport T M e he b =
      nativeTransport T M e he b ≫ τ := by
  let Q := quotientMap C o (T.action M.obj) (T.action M.obj)
  have : Epi Q := by unfold Q quotientMap; infer_instance
  apply (cancel_epi (T.value M M).comparison.inv).mp
  apply (cancel_epi Q).mp
  have hsquare : Q ≫ (T.value M M).comparison.inv ≫
      moduleComponent (B.symmetry M M).hom (op o) ≫ nativeTransport T M e he b =
      (β_ _ _).hom ≫ Q ≫ (T.value M M).comparison.inv ≫ nativeTransport T M e he b := by
    unfold nativeTransport Q
    rw [reassoc_of% (B.symmetry_normalized M M), Iso.inv_hom_id_assoc]
  rw [hsquare, ← Category.assoc (T.value M M).comparison.inv, ← Category.assoc Q _ τ]
  ext1 j
  apply tensor_ext
  intro p q h x y
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_braid, map_zsmul_unit,
    HomologicalComplex.comp_f _ τ, ModuleCat.comp_apply]
  unfold Q
  rw [nativeTransport_pure, nativeTransport_pure]
  exact hs h x y

/-- For a cofibrant module in a derived tensor model, transport a balanced chain pairing by an
equivariant first-factor isomorphism `e`. Suppose a cochain map from the tensor square agrees
on every native homogeneous generator with applying `e` to the first factor, pairing, then
applying a cochain map `w`. It equals transport followed by `w`. -/
theorem nativeTransport_comp (f : value C o (T.functor.obj (M, M)).obj ⟶ Y) (w : Z ⟶ Y)
    (hw : ∀ {p q j : ℤ} (h : p + q = j) (x : (value C o M.obj).X p)
      (y : (value C o M.obj).X q),
      (quotientMap C o (T.action M.obj) (T.action M.obj) ≫ (T.value M M).comparison.inv ≫ f).f j
        (tensorElement _ _ h x y) = w.f j (b.map h (e.hom.f p x) y)) :
    f = nativeTransport T M e he b ≫ w := by
  let Q := quotientMap C o (T.action M.obj) (T.action M.obj)
  have : Epi Q := by unfold Q quotientMap; infer_instance
  apply (cancel_epi (T.value M M).comparison.inv).mp
  apply (cancel_epi Q).mp
  rw [← Category.assoc _ _ w, ← Category.assoc Q _ w]
  ext1 j
  apply tensor_ext
  intro p q h x y
  unfold Q
  rw [HomologicalComplex.comp_f _ w, ModuleCat.comp_apply, nativeTransport_pure]
  exact hw h x y

end Native

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
