/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialSpec
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The sheaf of relative differentials of a smooth morphism to an affine scheme is locally free

* `KaehlerDifferential.linearEquivOfFormallyUnramified`: for `R → S → A` with `S` formally
  unramified over `R`, the canonical map `Ω[A⁄R] → Ω[A⁄S]` is an isomorphism;
* `AlgebraicGeometry.Scheme.Hom.isVectorBundle_kaehler`: for `f : X ⟶ Spec R` smooth of relative
  dimension `n`, the sheaf of relative differentials `f.kaehler` is locally free of rank `n`
  (`IsVectorBundle`).

Around every point, `f` is standard smooth of relative dimension `n` on an affine open `V` over an
affine open `U` of `Spec R`. Since `Γ(Spec R, U)` is formally unramified over `R`, the module
`Ω[Γ(X, V)⁄R]` is `Ω[Γ(X, V)⁄Γ(Spec R, U)]`, free of rank `n`. The restriction of `f.kaehler` to
`V` is the sheaf of differentials of `V ≅ Spec Γ(X, V)` over `R`
(`Scheme.Hom.kaehlerRestrictIso`, `Scheme.Hom.kaehlerIsoOfIso`), which is free on that basis
(`Scheme.kaehlerSpecIsoFree`).

Reference: the Stacks project, Morphisms of Schemes, Lemma 29.35.12 (Tag 02G1).
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace KaehlerDifferential

/-- If `S` is formally unramified over `R`, then for an `S`-algebra `A`, viewed as an `R`-algebra
through `S`, the canonical map `KaehlerDifferential.map R S A A : Ω[A⁄R] → Ω[A⁄S]`
(`d a ↦ d a`) is an isomorphism. -/
noncomputable def linearEquivOfFormallyUnramified (R S A : Type*) [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Algebra.FormallyUnramified R S] : Ω[A⁄R] ≃ₗ[A] Ω[A⁄S] :=
  LinearEquiv.ofBijective (KaehlerDifferential.map R S A A) ⟨fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub] at hxy
    obtain ⟨z, hz⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S A _).mp hxy
    rw [← sub_eq_zero, ← hz, Subsingleton.elim z 0, map_zero],
    KaehlerDifferential.map_surjective R S A⟩

end KaehlerDifferential

namespace AlgebraicGeometry

open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle trivialBundle)

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- On an open `V` of `X`, where `f : X ⟶ Spec R` is standard smooth of relative dimension `n`
over an affine open `U` of `Spec R`, the Kähler differentials of `Γ(X, V)` over `R` (through
`f.constToPresheaf.app (op V) : R ⟶ Γ(X, V)`) have a basis indexed by a type of cardinality `n`. -/
lemma exists_basis_kaehlerDifferential_appLE (f : X ⟶ Spec (.of R)) {n : ℕ}
    {U : (Spec (.of R)).Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    ∃ (ι : Type u), Cardinal.mk ι = n ∧ Nonempty (Module.Basis ι Γ(X, V)
      (CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op V)))) := by
  rcases subsingleton_or_nontrivial Γ(X, V) with hV | hV
  · let _ := (f.constToPresheaf.app (op V)).hom.toAlgebra
    have : Subsingleton (CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op V))) :=
      Module.subsingleton Γ(X, V) _
    exact ⟨ULift (Fin n), by simp, ⟨Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _)⟩⟩
  let ψ : CommRingCat.of R ⟶ Γ(Spec (.of R), U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.map (homOfLE le_top).op
  let _ : Algebra R Γ(Spec (.of R), U) := ψ.hom.toAlgebra
  let _ : Algebra Γ(Spec (.of R), U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  let _ : Algebra R Γ(X, V) := (f.constToPresheaf.app (op V)).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), U) Γ(X, V) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change _ = (ψ ≫ f.appLE U V e).hom r
    rw [Category.assoc, Scheme.Hom.map_appLE]
    rfl
  have : Algebra.FormallyUnramified R Γ(Spec (.of R), U) :=
    RingHom.FormallyUnramified.stableUnderComposition _ _
      (RingHom.FormallyUnramified.of_surjective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
      (by
        -- the restriction to the affine open `U` is étale (Mathlib's `Scheme.Hom.etale_appLE`)
        have h := Scheme.Hom.etale_appLE (𝟙 (Spec (.of R))) (isAffineOpen_top _) hU le_top
        convert h.formallyUnramified using 2
        simp [Scheme.Hom.appLE]
        rfl)
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(Spec (.of R), U) Γ(X, V) := h
  have : Algebra.IsStandardSmooth Γ(Spec (.of R), U) Γ(X, V) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let b := Module.Free.chooseBasis Γ(X, V) Ω[Γ(X, V)⁄Γ(Spec (.of R), U)]
  exact ⟨_, b.mk_eq_rank''.trans
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n),
    ⟨b.map (KaehlerDifferential.linearEquivOfFormallyUnramified R Γ(Spec (.of R), U)
      Γ(X, V)).symm⟩⟩

/-- **The sheaf of relative differentials of a smooth morphism to an affine scheme is locally
free.** For a morphism `f : X ⟶ Spec R` that is smooth of relative dimension `n`, the sheaf of
relative Kähler differentials `f.kaehler` is locally free of rank `n`. -/
theorem Scheme.Hom.isVectorBundle_kaehler (f : X ⟶ Spec (.of R)) (n : ℕ)
    [SmoothOfRelativeDimension n f] : IsVectorBundle f.kaehler n := by
  intro x
  obtain ⟨U, hU, V, hV, hxV, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  obtain ⟨ι, hι, ⟨b⟩⟩ := exists_basis_kaehlerDifferential_appLE f hU e h
  obtain ⟨eι⟩ := Cardinal.mk_eq_nat_iff.mp hι
  let φ := f.constToPresheaf.app (op V)
  refine ⟨V, hxV, ⟨?_⟩⟩
  have : (SheafOfModules.pushforward
      (Scheme.Hom.toRingCatSheafHom hV.isoSpec.hom)).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction hV.isoSpec.hom).isRightAdjoint
  have hφ : V.ι ≫ f = hV.isoSpec.hom ≫ Spec.map φ := by
    rw [← hV.fromSpec_comp_eq_Spec_map f, hV.isoSpec_hom_fromSpec_assoc]
  exact ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app f.kaehler).symm ≪≫
    f.kaehlerRestrictIso V.ι ≪≫ Scheme.Hom.kaehlerCongr hφ ≪≫
    Scheme.Hom.kaehlerIsoOfIso (Spec.map φ) hV.isoSpec ≪≫
    (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso (Scheme.kaehlerSpecIsoFree φ b) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso _ ι ≪≫
    Sigma.whiskerEquiv (f := fun _ : ι ↦ SheafOfModules.unit (V : Scheme).ringCatSheaf)
      (g := fun _ : ULift.{u} (Fin n) ↦ SheafOfModules.unit (V : Scheme).ringCatSheaf)
      (eι.trans Equiv.ulift.symm) (fun _ ↦ Iso.refl _) ≪≫
    Scheme.Modules.freeIsoTrivialBundle V n

end AlgebraicGeometry
