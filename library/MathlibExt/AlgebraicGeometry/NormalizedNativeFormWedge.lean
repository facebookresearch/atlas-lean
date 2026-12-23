/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
public import MathlibExt.AlgebraicGeometry.SimplicialFormWedge
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.NormalizedPairing
import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Positions

/-!
# The wedge of Moore-normalized simplicial one-forms

Let `k` be a commutative ring equipped with a `ℚ`-algebra structure, `Q` an algebra
replacement functor over `k`, `D` an affine de Rham system for `Q`, and `A` a simplicial
commutative `k`-algebra. In the model `D.forms A` of forms on the replacement `Q.functor.obj A`,
the wedge of two normalized one-forms is a normalized two-form. The cochain map pairs the inputs
by the signed shuffle followed by the degreewise exterior product.

## References

* [S. Eilenberg and J. A. Zilber, *On Products of Complexes*
  (§2)][eilenbergZilber1953products] (not read; unverified).
* [The Stacks Project Authors, *The Stacks Project*
  (Tag 0FKF)][stacks-project] (not read; unverified).
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels (wedge)
open scoped TensorProduct Pointwise

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

variable {k : Type u} [CommRing k] {A : SAlg k}

open EilenbergZilber
open scoped Simplicial

open HomologicalComplex ModuleMooreComplex
open HomologicalComplex.NonpositiveTensor
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
  (inversions inversions_positions leftProjection_positions rightProjection_positions)

private abbrev degree (K : ChainComplex (ModuleCat.{u} k) ℕ) {a : ℕ} {i : ℤ} (h : -(a : ℤ) = i) :=
  nonposIso K h

private def wedgeMap (M : SimplicialDRModel A) :
    normalizedForms M 1 ⊗ normalizedForms M 1 ⟶ normalizedForms M 2 :=
  normalizedPairing (simplicialWedge M)

private theorem simplicial_shuffle [Algebra ℚ k] (M : SimplicialDRModel A) (p q : ℕ)
    (x : (M.forms 1).obj (op ⦋p⦌)) (y : (M.forms 1).obj (op ⦋q⦌)) :
    (M.termIso 2 (op ⦋p + q⦌)).hom ((simplicialWedge M).app _
      (shuffleBidegree (M.forms 1) (M.forms 1) p q (x ⊗ₜ[k] y))) =
      formWedgeShuffle M p q ((M.termIso 1 _).hom x) ((M.termIso 1 _).hom y) := by
  classical
  unfold shuffleBidegree shuffleSummand
  erw [signedSum_apply]
  simp only [map_sum, map_zsmul]
  unfold formWedgeShuffle
  apply Fintype.sum_equiv (show Shuffle p q ≃
    MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle.Shuffle p q from
      Shuffle.equivLeftPositions)
  intro s
  have hsign : (shuffleSignZ s : k) = algebraMap ℚ k ((-1 : ℚ) ^
      inversions (Shuffle.equivLeftPositions s)) := by
    rw [Shuffle.shuffleSignZ_eq_neg_one_pow_crossingNumber, inversions_positions]
    simp
  rw [← Int.cast_smul_eq_zsmul k, hsign]
  simp only [map_pow, map_neg, map_one, Monoidal.tensorObj_obj, Nat.reduceAdd,
    formPull, Iso.hom_inv_id_apply]
  erw [leftProjection_positions s, rightProjection_positions s]
  congr 1
  exact simplicialWedge_tmul M _ _ _

private theorem wedge_component (M : SimplicialDRModel A) (p q : ℕ) :
    ιTensorObj (normalizedForms M 1) (normalizedForms M 1) (-(p : ℤ)) (-(q : ℤ))
        (-((p + q : ℕ) : ℤ)) (by omega) ≫ (wedgeMap M).f _ ≫
        (degree (moore (M.forms 2)) (a := p + q) rfl).hom =
      ((degree (moore (M.forms 1)) (a := p) rfl).hom ⊗ₘ
        (degree (moore (M.forms 1)) (a := q) rfl).hom) ≫
      ιTensorObj _ _ p q (p + q) rfl ≫ (normalizedShuffle (M.forms 1) (M.forms 1)).f _ ≫
        ((normalizedMooreComplex _).map (simplicialWedge M)).f _ :=
  normalizedPairing_component (simplicialWedge M) _ rfl rfl

/-- Assemble the literal signed polynomial/simplex wedge coefficients into their native cochain map.
-/
def normalized_native_form_wedge (k : Type u) [CommRing k] [Algebra ℚ k]
    (Q : AlgebraReplacementFunctor k) (D : AffineDRSystem Q) (A : SAlg k) :
    NormalizedFormWedge (D.forms A) where
  map := wedgeMap (D.forms A)
  normalized p q z w := by
    let M := D.forms A
    let X := M.forms 1
    let Y := M.forms 2
    let a := (degree (moore X) (a := p) rfl).hom z
    let b := (degree (moore X) (a := q) rfl).hom w
    change (M.termIso 2 _).hom (((inclusionOfMooreComplexMap Y).f (p + q))
      ((ιTensorObj (normalizedForms M 1) (normalizedForms M 1) _ _ _ _ ≫
        (wedgeMap M).f _ ≫ (degree (moore Y) (a := p + q) rfl).hom).hom (z ⊗ₜ[k] w))) = _
    rw [wedge_component]
    change (M.termIso 2 _).hom (termEquiv Y (p + q)
      (((normalizedMooreComplex _).map (simplicialWedge M)).f (p + q)
        ((normalizedShuffle X X).f _
          (ιTensorObj (moore X) (moore X) p q _ rfl (a ⊗ₜ[k] b))))).val = _
    rw [termEquiv_map_value (X ⊗ X)]
    change (M.termIso 2 _).hom ((simplicialWedge M).app _
      (((inclusionOfMooreComplexMap (X ⊗ X)).f _)
        ((normalizedShuffle X X).f _ (ιTensorObj (moore X) (moore X) p q _ rfl (a ⊗ₜ[k] b))))) = _
    rw [normalizedShuffle_apply]
    exact simplicial_shuffle M p q (termEquiv X p a).val (termEquiv X q b).val

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
