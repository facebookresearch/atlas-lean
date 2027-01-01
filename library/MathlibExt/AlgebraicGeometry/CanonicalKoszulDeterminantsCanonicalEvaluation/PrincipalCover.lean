/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ScalarSplittings

/-!
# A simultaneous principal cover

Given determinant scalar sources, a bounded acyclic complex of finite projectives and a finite
family of bounded finite-projective subset complexes admit a common finite principal cover. On
each nontrivial chart the subset terms and total cycles are free; the chosen scalar presentation
of the total complex has adapted kernel-and-lift bases. No global freeness is required.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : Type} [CommRing R]

/-- Near each prime, a finite projective module becomes free on a principal open and remains free
after further scalar extension there. -/
theorem free_neighborhood (p : PrimeSpectrum R) (M : ModuleCat.{0} R)
    [Module.Finite R M] [Module.Projective R M] : ∃ r ∉ p.asIdeal,
    ∀ (S : Type) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
      Module.Free S (S ⊗[R] M) := by
  have stalkFree : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule
      p.asIdeal.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have fp : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      (Localization.AtPrime p.asIdeal)
  refine ⟨r, hr, ?_⟩
  intro S _ _ hu
  let A := Localization.Away r
  let fromAway : Algebra A S := (IsLocalization.Away.lift (S := A) r hu).toAlgebra
  have tower : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq r hu x).symm
  have freeA : Module.Free A (A ⊗[R] M) := Module.Free.of_equiv
    (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)
  exact Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M)

/-- At each prime a single principal open trivializes every module in a finite family of finite
projective modules. -/
theorem common_neighborhood (p : PrimeSpectrum R) {ι : Type} [Finite ι] (M : ι → ModuleCat.{0} R)
    [∀ j, Module.Finite R (M j)] [∀ j, Module.Projective R (M j)] : ∃ r ∉ p.asIdeal,
    ∀ (S : Type) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
      ∀ j, Module.Free S (S ⊗[R] M j) := by
  classical
  let enumeration := Fintype.ofFinite ι
  choose r hr hf using fun j ↦ free_neighborhood p (M j)
  refine ⟨∏ j, r j, ?_, ?_⟩
  · simpa only [Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and, not_exists] using hr
  · intro S _ _ hu j
    apply hf j S
    exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem r (Finset.mem_univ j))) hu

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants
open scoped TensorProduct

variable (R S : CommRingCat.{0}) [Algebra R S]

/-- Freeness of the algebra tensor product gives freeness of the native categorical scalar
extension. -/
theorem freeExtension (X : ModuleCat.{0} R) (h : Module.Free S (S ⊗[R] X)) :
    Module.Free S ((ModuleCat.extendScalars (algebraMap R S)).obj X) := by
  let P (a : Algebra R S) := Module.Free S (S ⊗[R] X)
  change P (algebraMap R S).toAlgebra
  exact cast (congrArg P toAlgebra_algebraMap.symm) h

variable {R S} {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (C : BoundedProjectiveDeterminants.Complex R)

/-- Index the supported subset terms and the supported degrees of the total complex together. -/
abbrev indices := (Σ t, ↥(supportFinset (Q t))) ⊕ ↥(supportFinset C)

/-- The finite family of subset terms and total cycle modules to be made simultaneously free. -/
def family : indices Q C → ModuleCat.{0} R
  | .inl ⟨t, i⟩ => (Q t).cochain.X i.val
  | .inr i => ModuleCat.of R (cycles C i.val)

/-- A single principal neighborhood of a prime trivializes all subset terms and total cycles,
including their further extensions there. -/
theorem free_at_point (p : PrimeSpectrum R) (ac : ∀ i, Function.Surjective
    (boundaryMap R C i)) :
    ∃ r ∉ p.asIdeal, ∀ (S : Type) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
      (∀ t i, Module.Free S (S ⊗[R] (Q t).cochain.X i)) ∧
      (∀ i, Module.Free S (S ⊗[R] (cycles C i))) := by
  classical
  have fin : ∀ j, Module.Finite R (family Q C j) := by
    rintro (⟨t, i⟩ | i)
    · exact (Q t).finite i.val
    · exact cycles_finite C ac i.val
  have proj : ∀ j, Module.Projective R (family Q C j) := by
    rintro (⟨t, i⟩ | i)
    · exact (Q t).projective i.val
    · exact cycles_projective C ac i.val
  obtain ⟨r, hr, h⟩ := common_neighborhood p (family Q C)
  refine ⟨r, hr, ?_⟩
  intro S _ _ hu
  constructor
  · intro t i
    by_cases hi : i ∈ supportFinset (Q t)
    · exact h S hu (.inl ⟨t, i, hi⟩)
    · have z : IsZero ((Q t).cochain.X i) := by simpa [supportFinset, support] using hi
      have hZ := ModuleCat.subsingleton_of_isZero z
      infer_instance
  · intro i
    by_cases hi : i ∈ supportFinset C
    · exact h S hu (.inr ⟨i, hi⟩)
    · have z : IsZero (C.cochain.X i) := by simpa [supportFinset, support] using hi
      have hZ := ModuleCat.subsingleton_of_isZero z
      have hK : Subsingleton (cycles C i) := inferInstanceAs (Subsingleton ↥(LinearMap.ker _))
      infer_instance

open _root_.AlgebraicGeometry GlobalBoundedDeterminantModels

variable (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (I : DeterminantSources)

/-- A finite principal affine evaluation cover carrying actual subset bases and adapted cycle
bases. -/
def finiteCover (ac : ∀ i, Function.Surjective (boundaryMap R C i)) :
    {D : EvaluationCover I Q C // Finite D.index} := by
  classical
  choose r hr hf using fun p : PrimeSpectrum R ↦ free_at_point Q C p ac
  let U (p : PrimeSpectrum R) : Set (PrimeSpectrum R) := PrimeSpectrum.basicOpen (r p)
  have hU : Set.univ ⊆ ⋃ p, U p := fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hr p⟩
  have subcover := isCompact_univ.elim_finite_subcover U
    (fun p ↦ (PrimeSpectrum.basicOpen (r p)).isOpen) hU
  let s := subcover.choose
  have hs : Set.univ ⊆ ⋃ p ∈ s, U p := subcover.choose_spec
  let A (p : PrimeSpectrum R) := CommRingCat.of (Localization.Away (r p))
  let g (p : PrimeSpectrum R) : R ⟶ A p := CommRingCat.ofHom (algebraMap R (Localization.Away
      (r p)))
  have cov (p x : PrimeSpectrum R) (hx : x ∈ U p) : ∃ y : Spec (A p), Spec.map (g p) y = x := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r p))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (r p)) (r p)]
    exact hx
  have nn (p : PrimeSpectrum R) : Nontrivial (A p) := (cov p p (hr p)).choose.nontrivial
  have fk := cycles_projective C ac
  choose e he₁ he₂ using fun i ↦ splitStep C i (quotientMap_surj C ac i)
  refine ⟨{ index := ↥s
            ring := fun p ↦ A p.val
            element := fun p ↦ r p.val
            map := fun p ↦ g p.val
            algebra := fun p ↦ inferInstanceAs (Algebra R (Localization.Away (r p.val)))
            map_normalized := fun _ ↦ rfl
            localization := fun p ↦ inferInstanceAs (IsLocalization.Away (r p.val)
              (Localization.Away (r p.val)))
            openMap := fun p ↦ Scheme.isOpenImmersion_SpecMap_localizationAway (r p.val)
            cover := ?_
            subsetBases := ?_
            adaptedBases := ?_ }, (inferInstance : Finite ↥s)⟩
  · intro x
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨p, hp⟩, cov p x hx⟩
  · intro p t
    apply freeBases
    intro i
    let a := (HomologicalComplex.eval _ _ i).mapIso (I.scalar (g p.val) (Q t)).cochain
    have hf' := (hf p.val (Localization.Away (r p.val)) (IsLocalization.Away.algebraMap_isUnit
        _)).1 t i
    have hf'' := freeExtension R (A p.val) ((Q t).cochain.X i) hf'
    exact Module.Free.of_equiv' hf'' a.symm.toLinearEquiv
  · intro p
    let D := I.scalar (g p.val) C
    let T := I.terms (g p.val) C
    apply adaptedBases D.target (scalar_acyclic (g p.val) D e he₁ he₂ T)
    intro i
    have hf' := (hf p.val (Localization.Away (r p.val)) (IsLocalization.Away.algebraMap_isUnit
        _)).2 i
    have hf'' := freeExtension R (A p.val) (ModuleCat.of R (cycles C i)) hf'
    exact Module.Free.of_equiv (scalarCyclesIso (g p.val) D e he₁ he₂ T i).symm

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
