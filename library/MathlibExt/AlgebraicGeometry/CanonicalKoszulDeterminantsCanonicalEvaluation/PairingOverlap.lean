/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.AssemblyOverlap
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Descent
public import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources

/-!
# Coordinates of the subset pairing on overlaps

For a family of bounded finite-projective subset complexes with determinant sources, suppose the
direct chart carries the subset bases transported from an intermediate chart. For any normalized
scalar tensor, unit and dual comparisons on the two charts, the signed pairing coordinates agree
on original vectors after the intervening ring map.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants BoundedScalarDeterminants
open GlobalBoundedDeterminantModels DeterminantScalarTensorModels
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R A S : CommRingCat.{0}}

private theorem cast_at_unit (a : R ⟶ A) {L M : ModuleCat.{0} R} {N P : ModuleCat.{0} A}
    (u : L = M) (v : N = P) (e : (ModuleCat.extendScalars a.hom).obj M ≅ P)
    (he : ((ModuleCat.extendScalars a.hom).obj M ≅ P) = ((ModuleCat.extendScalars a.hom).obj L ≅ N))
    (f : Module.Dual A P) (hf : Module.Dual A P = Module.Dual A N) (x : L) :
    (cast hf f) ((cast he e).hom (vector a L x)) = f (e.hom (vector a M ((eqToIso u).hom x))) := by
  subst u; subst v; rfl

private theorem dual_eval (M : ModuleCat.{0} R) (a : R ⟶ A) (V : ScalarTensorSources a)
    [hf : Module.Finite R M] [hp : Module.Projective R M] (f : Module.Dual R M)
    (y : (ModuleCat.extendScalars a.hom).obj M) :
    ((V.dual M hf hp).hom (vector a (dualLine M) f)) y = nativeEval M a f y := by
  let lhs := (V.dual M hf hp).hom (vector a (dualLine M) f)
  have eq : ModuleCat.ofHom lhs = ModuleCat.ofHom (nativeEval M a f) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    exact (by simpa only [one_smul, one_mul] using V.dual_normalized M hf hp 1 1 f x :
      lhs (vector a M x) = a.hom (f x)) |>.trans (nativeEval_unit M a f x).symm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y

variable (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (projective : ∀ A : CommRingCat.{0}, ProjectiveSources A) (I : DeterminantSources) (a : R ⟶ A)
    (g : A ⟶ S)
  {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (U : FreeSubsetBases A (scalarFamily I a Q)) (V : ScalarTensorSources a)
    (V' : ScalarTensorSources (a ≫ g))

private def factorCoeff (t : Finset (Fin m)) (x : signedFactor R Q t) : A :=
  (subsetFrame (scalarFamily I a Q) U t).coord ((scalarFactorComparison I a Q V t).hom
    (vector a _ x))

private theorem pos_coeff (t : Finset (Fin m)) (ht : RelativeDeterminantPairings.IsPositive t)
    (x : signedFactor R Q t) :
    factorCoeff derived projective I a Q U V t x = (originalFrame a (I.scalar a (Q t)) (I.terms a
      (Q t)) (U t) (I.comparison a (Q t))).coord
      (vector a _ ((eqToIso (show signedFactor R Q t = determinantObject R (Q t) by simp
        [signedFactor, ht])).hom x)) := by
  classical
  let L := determinantObject R (Q t)
  let U' := tensorFrame (scalarFamily I a Q t) (U t) (degrees A (scalarFamily I a Q t))
  have u : signedFactor R Q t = L := by simp [signedFactor, ht, L]
  have v : signedFactor A (scalarFamily I a Q) t = determinantObject A (scalarFamily I a Q
      t) := by simp [signedFactor, ht]
  simp only [factorCoeff, subsetFrame, signedFrame, dite_eq_left ht, transport_coord,
    scalarFactorComparison]
  exact cast_at_unit a u v (I.comparison a (Q t)).comparison _ U'.coord _ x

private theorem neg_coeff (t : Finset (Fin m)) (ht : ¬RelativeDeterminantPairings.IsPositive t)
    (x : signedFactor R Q t) : factorCoeff derived projective I a Q U V t x =
      nativeEval (determinantObject R (Q t)) a ((eqToIso (show signedFactor R Q t = dualLine
        (determinantObject R (Q t)) by
        simp [signedFactor, ht, dualLine])).hom x)
        (originalFrame a (I.scalar a (Q t)) (I.terms a (Q t)) (U t) (I.comparison a
          (Q t))).vec := by
  classical
  let L := determinantObject R (Q t)
  have inv := determinantObject_invertible R (Q t)
  let D := (I.comparison a (Q t)).comparison
  let F := tensorFrame (scalarFamily I a Q t) (U t) (degrees A (scalarFamily I a Q t))
  let e := V.dual L inferInstance inferInstance ≪≫ D.toLinearEquiv.symm.dualMap.toModuleIso
  have u : signedFactor R Q t = dualLine L := by simp [signedFactor, ht, dualLine, L]
  have v : signedFactor A (scalarFamily I a Q) t = dualLine (determinantObject A
      (scalarFamily I a Q t)) := by simp [signedFactor, ht, dualLine]
  simp only [factorCoeff, subsetFrame, signedFrame, dite_eq_right ht, transport_coord,
    scalarFactorComparison]
  exact (cast_at_unit a u v e _ F.dual.coord _ x).trans (dual_eval L a V ((eqToIso u).hom x)
    (D.inv F.vec))

private theorem factor_coeff_square (t : Finset (Fin m)) (x : signedFactor R Q t) :
    factorCoeff derived projective I (a ≫ g) Q (pushSubset derived I a g Q U) V' t x =
      g.hom (factorCoeff derived projective I a Q U V t x) := by
  let D := I.scalar a (Q t)
  let E := I.scalar g D.target
  let F := I.scalar (a ≫ g) (Q t)
  have H := original_square a g D F E (I.terms a (Q t)) (I.terms (a ≫ g) (Q t)) (U t) _
    (push_wedge a g D F E (U t)) (I.comparison a (Q t)) (I.comparison (a ≫ g) (Q t))
  by_cases ht : RelativeDeterminantPairings.IsPositive t
  · rw [pos_coeff _ _ _ _ _ _ _ _ ht, pos_coeff _ _ _ _ _ _ _ _ ht]
    exact H _
  · rw [neg_coeff _ _ _ _ _ _ _ _ ht, neg_coeff _ _ _ _ _ _ _ _ ht]
    have H' := frame_square_vec a g _ _ H
    exact (congrArg (nativeEval _ _ _) H'.symm).trans (nativeEval_tower _ _ _ _ _)

/-- The signed subset pairing frame transported back through the normalized scalar comparison. -/
def originalPairFrame (ss : List (Finset (Fin m))) : Frame ((ModuleCat.extendScalars a.hom).obj
    (pairingFold R Q ss)) :=
  (pairingFrame (scalarFamily I a Q) U ss).map (scalarPairingFoldComparison I a Q V ss).symm

private theorem pair_coeff_cons (t : Finset (Fin m)) (ss : List (Finset (Fin m)))
    (x : signedFactor R Q t) (y : pairingFold R Q ss) :
    (originalPairFrame derived projective I a Q U V (t::ss)).coord (vector a _ (x ⊗ₜ[R] y)) =
      factorCoeff derived projective I a Q U V t x * (originalPairFrame derived projective I
        a Q U V ss).coord (vector a _ y) := by
  let f := scalarFactorComparison I a Q V t
  let q := scalarPairingFoldComparison I a Q V ss
  let F := (pairingFrame (scalarFamily I a Q) U (t :: ss)).coord
  let e := tensorIso f q
  have eq := V.tensor_normalized (signedFactor R Q t) (pairingFold R Q ss) 1 x y
  simp only [one_smul] at eq
  exact congrArg (fun z ↦ F (e.hom z)) eq

private theorem pair_coeff_nil (x : R) : (originalPairFrame derived projective I a Q U V []).coord
    (vector a (pairingFold R Q []) x) = a.hom x := by
  have H := V.unit_normalized 1 x
  simp only [one_smul, one_mul] at H
  exact H

/-- On original pairing vectors, the comparison coordinates commute with a chart transition and
transported subset bases. -/
theorem pair_square (ss : List (Finset (Fin m))) (x : pairingFold R Q ss) :
    (originalPairFrame derived projective I (a ≫ g) Q (pushSubset derived I a g Q U) V' ss).coord
      (vector (a ≫ g) _ x) =
      g.hom ((originalPairFrame derived projective I a Q U V ss).coord (vector a _ x)) := by
  induction ss with
  | nil =>
    exact (pair_coeff_nil derived projective I _ Q _ V' x).trans (congrArg g.hom
      (pair_coeff_nil derived projective I a Q U V x)).symm
  | cons t ss ih =>
    let L := (originalPairFrame derived projective I (a ≫ g) Q (pushSubset derived I a g Q U) V'
        (t::ss)).coord.comp (unitSemi (a ≫ g) _)
    let G := (originalPairFrame derived projective I a Q U V (t::ss)).coord.comp (unitSemi a _)
    suffices ∀ z : signedFactor R Q t ⊗[R] pairingFold R Q ss, L z = g.hom (G z) from this x
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      exact (pair_coeff_cons derived projective I _ Q _ V' t ss x y).trans
        ((congrArg₂ (· * ·) (factor_coeff_square derived projective I a g Q U V V' t x)
          (ih y)).trans
          ((g.hom.map_mul _ _).symm.trans (congrArg g.hom (pair_coeff_cons derived projective
            I a Q U V t ss x y).symm)))
    | add x y hx hy => exact (L.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
        ((g.hom.map_add _ _).symm.trans (congrArg g.hom (G.map_add x y).symm)))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
