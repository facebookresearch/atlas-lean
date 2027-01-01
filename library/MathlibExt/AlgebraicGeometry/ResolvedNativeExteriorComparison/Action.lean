/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
public import MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons

/-!
# Identifying the given scalar action and wedge

For a simplicial de Rham model over a simplicial commutative algebra and a shuffle
algebra functor over the same commutative base ring, the normalized wedge formula
determines the shuffle of exterior multiplication. Given an algebra replacement functor,
an affine de Rham system, a simplicial algebra, a resolved cotangent module and a derived
tensor model on the replacement, the prescribed action gives the left scalar shuffle.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open scoped Simplicial
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)
    (N : ShuffleAlgebraFunctor k)
local notation "U" => family M 1

private theorem coefficient_injective (p n : ℕ) :
    Function.Injective (formCoefficient M p n) :=
  (coord M p _).injective.comp (Moore.incl_injective _ n)

private theorem scalar (p q : ℕ)
    (x : (normalizeModule (Family.regular R).val).X (-(p : ℤ)))
    (y : (normalizeModule (U).val).X (-(q : ℤ))) :
    formCoefficient M 1 (p + q)
      (((U).left.shuffle N).f _ (tensorElement _ _ (by omega) x y)) =
    formScalarShuffle M p q (coefficient R p x) (formCoefficient M 1 q y) := by
  change coord M 1 _ (Moore.incl (U).val (p + q) _) = _
  rw [Pairing.shuffle_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul]
  congr 1
  change equiv M 1 _ (R.map (leftProjection s).op (coefficient R p x) •
    (U).val.map (rightProjection s).op (Moore.incl _ q y)) = _
  rw [map_smul, equiv_map]
  rfl

/-- For a simplicial de Rham model over a simplicial commutative algebra and a shuffle algebra
functor over the same commutative base ring, every wedge satisfying the normalized coefficient
formula equals the shuffle of ordinary exterior multiplication. -/
theorem wedge_eq (W : NormalizedFormWedge M) : W.map = (pairing M).shuffle N := by
  apply Moore.tensor_hom_ext
  intro p q x y
  apply coefficient_injective M 2 (p + q)
  refine (W.normalized p q x y).trans (Eq.symm ?_)
  change coord M 2 _ (Moore.incl (family M 2).val (p + q) _) = _
  erw [Pairing.shuffle_apply (pairing M) N p q x y, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul]
  congr 1
  change equiv M 2 _ ((equiv M 2 _).symm (exteriorPower.wedge _ _ 1 1
    (equiv M 1 _ ((U).val.map (leftProjection s).op (Moore.incl _ p x)))
    (equiv M 1 _ ((U).val.map (rightProjection s).op (Moore.incl _ q y))))) = _
  rw [LinearEquiv.apply_symm_apply, equiv_map, equiv_map]
  rfl

variable {N} {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {A : SAlg k}
    (P : ResolvedCotangentModule N D A)
    (T : DerivedTensorModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit)

private theorem vanish {X : Cochains k} {Z : SimplicialObject (ModuleCat.{u} k)}
    (e : X ≅ normalizeModule Z) {i : ℤ} (hi : 0 < i) (x : X.X i) : x = 0 := by
  erw [← (HomologicalComplex.Hom.isoApp e i).hom_inv_id_apply x,
    Moore.pos hi (e.hom.f i x), map_zero]

/-- Given a shuffle algebra functor over a commutative ring, an algebra replacement functor, an
affine de Rham system, a simplicial algebra and a derived tensor model on the replacement, the
resolved cotangent module with its specified value isomorphism gives coefficients for the left
shuffle action on normalized one-forms. -/
def coefficients : Coefficients N (family (D.forms A) 1) where
  M := P.module
  L := T.action P.module.obj
  e := P.value
  act {i j r} h a z := by
    by_cases hi : 0 < i
    · rw [vanish (N.model _).complexIso hi a]
      simp [tensorElement]
    by_cases hj : 0 < j
    · rw [vanish P.value hj z]
      simp [tensorElement]
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨(-i).toNat, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = -(q : ℤ) := ⟨(-j).toNat, by omega⟩
    obtain rfl : -((p + q : ℕ) : ℤ) = r := by omega
    apply coefficient_injective (D.forms A) 1 (p + q)
    have hv : (T.action P.module.obj).map.f _ (tensorElement _ _ h a z) =
        moduleAction P.module.obj (op PUnit.unit) a (by omega : -(q : ℤ) + -(p : ℤ) =
          -((p + q : ℕ) : ℤ)) z :=
      (T.action P.module.obj).normalized _ _ _ h a z
    erw [hv, P.action p q a z]
    exact (scalar (D.forms A) N p q _ _).symm

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
