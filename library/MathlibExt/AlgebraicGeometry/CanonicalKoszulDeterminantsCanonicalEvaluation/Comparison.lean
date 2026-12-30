/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BasisIndependence
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.PairingOverlap
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ProductDeterminant
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Torsion

/-!
# Descent of the comparison isomorphism

Given determinant sources, a fixed assembly of bounded finite-projective complexes, and an
evaluation cover, the chart comparisons descend to an isomorphism of the two original lines. The
cover elements span the unit ideal; subset bases persist after base change, and the comparisons
and their inverses agree on overlaps. The global map has the prescribed normalization for every
ring map, normalized scalar tensor comparison, and choice of free subset bases.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants BoundedScalarDeterminants
open GlobalBoundedDeterminantModels DeterminantScalarTensorModels
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : CommRingCat.{0}} (d : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (p : ∀ A : CommRingCat.{0}, ProjectiveSources A) (I : DeterminantSources) {m : ℕ}
  (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
    (C : BoundedProjectiveDeterminants.Complex R)
  (T : TermAssembly R C Q)

/-- The data for comparing the two scalar-extended lines: subset term bases and normalized scalar
tensor comparisons. -/
abbrev CmpCharts {A : CommRingCat.{0}} (a : R ⟶ A) := FreeSubsetBases A (scalarFamily I a Q)
    × ScalarTensorSources a

private abbrev assembledModel {A : CommRingCat.{0}} (a : R ⟶ A) (U : FreeSubsetBases A
    (scalarFamily I a Q)) :=
  assembledFree (scalarFamily I a Q) U (I.scalar a C).target (localizedAssembly d I a Q C
    T).toTermAssembly

private abbrev sourceFrame {A : CommRingCat.{0}} (a : R ⟶ A) (U : FreeSubsetBases A
    (scalarFamily I a Q)) :=
  originalFrame a (I.scalar a C) (I.terms a C) (assembledModel d I Q C T a U) (I.comparison a C)

private abbrev targetFrame {A : CommRingCat.{0}} (a : R ⟶ A) (q : CmpCharts d I Q a) :=
  originalPairFrame d p I a Q q.1 q.2 (subsets m)

/-- The free-chart comparison expressed between the scalar extensions of the two original lines.
-/
def preparedIso {A : CommRingCat.{0}} (a : R ⟶ A) (q : CmpCharts d I Q a) :
    (ModuleCat.extendScalars a.hom).obj (determinantObject R C) ≅ (ModuleCat.extendScalars
      a.hom).obj (pairingObject R Q) :=
  (I.comparison a C).comparison ≪≫
    chartComparison (I.scalar a C).target (scalarFamily I a Q) q.1 (exactSources A _)
      (localizedAssembly d I a Q C T).toTermAssembly ≪≫
      (scalarPairingComparison I a Q q.2).symm

private theorem prepared_frame {A : CommRingCat.{0}} (a : R ⟶ A) (q : CmpCharts d I Q a) :
    preparedIso d p I Q C T a q = ((sourceFrame d p I Q C T a q.1).iso (targetFrame d p I Q
      a q)).toModuleIso := by
  let D := (I.scalar a C).target
  let Z := scalarFamily I a Q
  let U := (localizedAssembly d I a Q C T).toTermAssembly
  let E := exactSources A Z
  let H := (I.comparison a C).comparison
  let J := scalarPairingComparison I a Q q.2
  let w := tensorFrame D (assembledModel d I Q C T a q.1) (degrees A D)
  let b := assembledFrame D Z q.1 E U (degrees A D)
  let z := pairingFrame Z q.1 (subsets m)
  have he : w = b := Frame.ext_vec _ _ ((tensor_vec ..).trans
    ((assembledBasis_vectors Z q.1 E D U _).trans (assembled_vec D Z q.1 E U _).symm))
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change J.inv (b.coord (H.hom x) • z.vec) = w.coord (H.hom x) • J.inv z.vec
  exact (J.inv.hom.map_smul _ _).trans (congrArg (fun u : Frame (determinantObject A D) ↦ u.coord
    (H.hom x) • J.inv z.vec) he.symm)

private theorem change_subset {A : CommRingCat.{0}} (a : R ⟶ A) (q : CmpCharts d I Q a)
    (U : FreeSubsetBases A (scalarFamily I a Q)) : preparedIso d p I Q C T a q = preparedIso
      d p I Q C T a (U, q.2) := by
  unfold preparedIso
  rw [chartComparison_independent _ _ q.1 U]

private theorem source_square {A S : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ S)
    (B : FreeSubsetBases A (scalarFamily I a Q))
    (x : determinantObject R C) :
    (sourceFrame d p I Q C T (a ≫ g) (pushSubset d I a g Q B)).coord (vector (a ≫ g) _ x) =
    g.hom ((sourceFrame d p I Q C T a B).coord (vector a _ x)) := by
  apply original_square a g _ _ (I.scalar g (I.scalar a C).target)
  exact assembled_wedge d I a g Q C T (localizedAssembly d I a Q C T) (localizedAssembly d I
    (a ≫ g) Q C T) B

private theorem prepared_forward {A S : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ S)
    (q : CmpCharts d I Q a)
    (r : CmpCharts d I Q (a ≫ g)) (x : determinantObject R C) :
    (preparedIso d p I Q C T (a ≫ g) r).hom (vector (a ≫ g) _ x) =
      towerMap a g (pairingObject R Q) ((preparedIso d p I Q C T a q).hom (vector a _ x)) := by
  let U := pushSubset d I a g Q q.1
  rw [change_subset d p I Q C T _ r U, prepared_frame, prepared_frame]
  have hv := frame_square_vec a g _ _ (pair_square d p I a g Q q.1 q.2 r.2 (subsets m))
  exact (congrArg₂ (· • ·) (source_square d p I Q C T a g q.1 x) hv.symm).trans
    ((towerMap a g _).map_smulₛₗ _ _).symm

private theorem prepared_backward {A S : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ S)
    (q : CmpCharts d I Q a)
    (r : CmpCharts d I Q (a ≫ g)) (x : pairingObject R Q) :
    (preparedIso d p I Q C T (a ≫ g) r).inv (vector (a ≫ g) _ x) =
      towerMap a g (determinantObject R C) ((preparedIso d p I Q C T a q).inv (vector a _ x)) := by
  let U := pushSubset d I a g Q q.1
  rw [change_subset d p I Q C T _ r U, prepared_frame, prepared_frame]
  have hv := frame_square_vec a g _ _ (source_square d p I Q C T a g q.1)
  exact (congrArg₂ (· • ·) (pair_square d p I a g Q q.1 q.2 r.2 (subsets m) x) hv.symm).trans
    ((towerMap a g _).map_smulₛₗ _ _).symm

/-- Comparison charts remain inhabited after further scalar extension. -/
theorem cmpPush : HasPush (CmpCharts d I Q) := fun a g q ↦
  ⟨pushSubset d I a g Q q.1,
    WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.scalarTensorSources (a ≫ g)⟩

include p in
private theorem pairing_invertible (ss : List (Finset (Fin m))) : Module.Invertible R
    (pairingFold R Q ss) := by
  classical
  have factor (t : Finset (Fin m)) : Module.Invertible R (signedFactor R Q t) := by
    have h := determinantObject_invertible R (Q t)
    by_cases ht : RelativeDeterminantPairings.IsPositive t
    · have e : signedFactor R Q t = determinantObject R (Q t) := by simp [signedFactor, ht]
      rw [e]; exact h
    · have e : signedFactor R Q t = ModuleCat.of R (Module.Dual R (determinantObject R
      (Q t))) := by simp [signedFactor, ht]
      rw [e]; infer_instance
  induction ss with
  | nil => exact inferInstanceAs (Module.Invertible R R)
  | cons t ss ih =>
    exact inferInstanceAs (Module.Invertible R (signedFactor R Q t ⊗[R] pairingFold R Q ss))

/-- The normalized comparisons on the free charts descend to an isomorphism with the prescribed
action after every scalar extension. -/
theorem exists_comparison (cv : EvaluationCover I Q C) : ∃ e : determinantObject R C ≅
    pairingObject R Q,
    ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (V : ScalarTensorSources a) (U : FreeSubsetBases A
      (scalarFamily I a Q)),
      (localizedComparison I Q C e V).hom (assembledVector A (I.scalar a C).target
        (scalarFamily I a Q)
        (exactSources A _) (localizedAssembly d I a Q C T).toTermAssembly U) = pairingVector A
          (scalarFamily I a Q) U (subsets m) := by
  let P := @CmpCharts R d I m Q
  let push : HasPush (@P) := cmpPush d I Q
  obtain ⟨s, hs, ht⟩ := principalCharts d I Q C cv (@P) push
    (fun c ↦ (cv.subsetBases c,
      WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.scalarTensorSources (cv.map c)))
  have sourceInv := determinantObject_invertible R C
  have targetInv : Module.Invertible R (pairingObject R Q) := pairing_invertible p Q _
  obtain ⟨e, he⟩ := descendIso (determinantObject R C) (pairingObject R Q) (@P) push s hs (fun r ↦
    (ht r).some)
    (fun a q ↦ preparedIso d p I Q C T a q) (fun a g q r x ↦ prepared_forward d p I Q C T a g q r x)
    (fun a g q r x ↦ prepared_backward d p I Q C T a g q r x)
  refine ⟨e, ?_⟩
  intro A a V U
  have eq := he a (U, V)
  unfold localizedComparison
  rw [eq]
  have hc : (I.comparison a C).comparison.symm ≪≫ preparedIso d p I Q C T a (U, V) ≪≫
      scalarPairingComparison I a Q V =
      chartComparison (I.scalar a C).target (scalarFamily I a Q) U (exactSources A _)
        (localizedAssembly d I a Q C T).toTermAssembly := by
    apply Iso.ext
    simp [preparedIso]
  rw [hc]
  exact chartComparison_own _ _ _ _ _

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
