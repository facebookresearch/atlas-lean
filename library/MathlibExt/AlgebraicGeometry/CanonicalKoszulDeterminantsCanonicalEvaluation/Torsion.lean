/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Descent
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.PrincipalCover
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsTorsionIndependent

/-!
# Descent of the torsion generator

For a bounded acyclic finite-projective complex, determinant sources and a supplied evaluation
cover give a global determinant vector. The principal elements span the unit ideal, adapted
bases persist under base change, and the normalized torsions agree on chart overlaps. The global
vector restricts to the adapted-basis torsion for every ring map and every adapted basis.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants BoundedScalarDeterminants
open GlobalBoundedDeterminantModels DeterminantScalarTensorModels
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : CommRingCat.{0}}
    (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (projective : ∀ A : CommRingCat.{0}, ProjectiveSources A) (I : DeterminantSources)
  {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
    (C : BoundedProjectiveDeterminants.Complex R)
  (ac : ∀ i, Function.Surjective (boundaryMap R C i))

universe u

/-- A genuine evaluation cover yields a unit-ideal family of principal localizations carrying any
base-change-stable data available on the cover. -/
theorem principalCharts (cv : EvaluationCover I Q C) (P : ∀ {A : CommRingCat.{0}}, (R ⟶ A) → Type u)
    (push : HasPush P) (p : ∀ c, P (cv.map c)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ r : s, Nonempty (P (toAway r.val)) := by
  refine ⟨Set.range cv.element, ?_, ?_⟩
  · by_contra hn
    obtain ⟨J, hJ, hle⟩ := (Ideal.span (Set.range cv.element)).exists_le_maximal hn
    let x : PrimeSpectrum R := ⟨J, hJ.isPrime⟩
    obtain ⟨c, y, he⟩ := cv.cover x
    let alg := cv.algebra c
    have loc := cv.localization c
    have hm : algebraMap R (cv.ring c) (cv.element c) ∈ y.asIdeal := by
      rw [← cv.map_normalized c]
      change cv.element c ∈ ((Spec.map (cv.map c)) y).asIdeal
      rw [he]
      exact hle (Ideal.subset_span (Set.mem_range_self c))
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (IsLocalization.Away.algebraMap_isUnit
      _))
  · rintro ⟨r, c, rfl⟩
    let alg := cv.algebra c
    have loc := cv.localization c
    let e := IsLocalization.algEquiv (Submonoid.powers (cv.element c)) (cv.ring c)
        (Localization.Away (cv.element c))
    let f : cv.ring c ⟶ awayRing (cv.element c) := CommRingCat.ofHom e.toRingHom
    have eq : cv.map c ≫ f = toAway (cv.element c) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change e ((cv.map c).hom r) = _
      rw [cv.map_normalized]
      exact e.commutes r
    exact eq ▸ push (cv.map c) f (p c)

include ac in
/-- The chosen scalar presentation of a bounded acyclic projective complex remains acyclic for
every ring map. -/
theorem target_acyclic {A : CommRingCat.{0}} (a : R ⟶ A) :
    ∀ i, Function.Surjective (boundaryMap A (I.scalar a C).target i) := by
  have fk := cycles_projective C ac
  choose e he₁ he₂ using fun i ↦ splitStep C i (quotientMap_surj C ac i)
  exact scalar_acyclic a (I.scalar a C) e he₁ he₂ (I.terms a C)

/-- The adapted bases available for the scalar presentation of a fixed complex on a chart. -/
abbrev TorCharts {A : CommRingCat.{0}} (a : R ⟶ A) := AdaptedBases A (I.scalar a C).target

include ac in
/-- An adapted basis gives inhabited adapted-basis data after any further scalar extension of the
original acyclic complex. -/
theorem torPush : HasPush (TorCharts derived I C) := fun a g p ↦
  ⟨pushAdapted a g (I.scalar a C) (I.scalar (a ≫ g) C) (I.scalar g (I.scalar a C).target)
    (I.terms g (I.scalar a C).target) p (target_acyclic derived I C ac (a ≫ g))⟩

/-- Transport the adapted-basis torsion to the scalar extension of the original determinant. -/
def originalTorsion {A : CommRingCat.{0}} (a : R ⟶ A) (p : TorCharts derived I C a) :=
  (I.comparison a C).comparison.inv (acyclicTorsion A (I.scalar a C).target p)

private theorem originalFrame_vec {R A : CommRingCat.{0}} [ProjectiveSources A] (a : R ⟶ A)
    {C : BoundedProjectiveDeterminants.Complex R} (D : ScalarPresentation a C)
      (U : TermSources a C D)
    (B : FreeBases A D.target) (H : ScalarComparison a C D U) :
    (originalFrame a D U B H).vec = H.comparison.inv (determinantVector A D.target B) :=
  congrArg H.comparison.inv (tensor_vec D.target B (degrees A D.target))

include projective ac in
/-- Chart torsion in the extended original line commutes with further scalar extension for any two
adapted basis choices. -/
theorem originalTorsion_natural {A S : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ S)
    (p : TorCharts derived I C a) (q : TorCharts derived I C (a ≫ g)) :
    originalTorsion derived I C (a ≫ g) q = towerMap a g (determinantObject R C)
      (originalTorsion derived I C a p) := by
  let D := I.scalar a C
  let F := I.scalar (a ≫ g) C
  let E := I.scalar g D.target
  let q' := pushAdapted a g D F E (I.terms g D.target) p (target_acyclic derived I C ac (a ≫ g))
  have hw := push_wedge a g D F E p.asFree
  have h := frame_square_vec a g _ _ (original_square a g D F E (I.terms a C) (I.terms (a ≫ g) C)
    p.asFree (pushFree a g D F E p.asFree) hw (I.comparison a C) (I.comparison (a ≫ g) C))
  rw [originalFrame_vec, originalFrame_vec] at h
  exact (congrArg (I.comparison (a ≫ g) C).comparison.inv
    (WantedExt.AlgebraicGeometry.CanonicalKoszulDeterminants.torsion_independent S F.target
      q q')).trans h.symm

include projective ac in
/-- The chartwise adapted torsions descend to a single original determinant vector normalized for
every scalar map and adapted basis. -/
theorem exists_torsion (cv : EvaluationCover I Q C) : ∃ x : determinantObject R C,
    ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (p : AdaptedBases A (I.scalar a C).target),
      (I.comparison a C).comparison.hom (vector a _ x) = acyclicTorsion A (I.scalar a C).target
        p := by
  let P := @TorCharts R derived I C
  let ps : HasPush (@P) := torPush derived I C ac
  obtain ⟨s, hs, ht⟩ := principalCharts derived I Q C cv (@P) ps cv.adaptedBases
  have inv := determinantObject_invertible R C
  obtain ⟨x, hx⟩ := descendVectors (determinantObject R C) (@P) ps s hs (fun r ↦ (ht r).some)
    (fun a p ↦ originalTorsion derived I C a p) (fun a g p q ↦ originalTorsion_natural derived
      projective I C ac a g p q)
  refine ⟨x, fun a p ↦ ?_⟩
  exact (I.comparison a C).comparison.toLinearEquiv.eq_symm_apply.mp (hx a p)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
