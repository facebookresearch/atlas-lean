/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.InjectiveTailResolution
public import MathlibExt.Algebra.Homology.CochainComplex.ShiftHomologyPointwise
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.CategoryTheory.Abelian.RightDerived
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite upper amplitude of right-derived functors

Suppose the ordinary right-derived functors of an additive functor `F`
vanish uniformly in degrees greater than `d`. If an integer cochain complex
`I` of injectives has cohomology only in degrees at most `b`, then applying
`F` termwise has cohomology only in degrees at most `b+d`. This statement
does not require `I` to be bounded below. The nonnegative tail of a shifted
`I` computes the required ordinary right-derived object of an actual cycle.

For the native bounded-below right-derived functor, enough injectives supply
an injective representative and the canonical derived unit supplies its
comparison. Thus `R⁺F` sends `D⁺_{≤b}` into `D⁺_{≤b+d}`. The upper bound is
`FunctorFamily.VanishesAbove`; no nonzero value in degree `d` is assumed.

The complex theorem applies to unbounded-below injective models. Applying it
to a total derived functor requires an actual such model for that functor;
the bounded-below construction alone does not assert that model exists.
-/

@[expose] public section
noncomputable section

open CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- If the ordinary right-derived functors of an additive `F` vanish above
`d` and an integer complex of injectives `I` has cohomology only in degrees
at most `b`, then `F` applied termwise to `I` has cohomology only in degrees
at most `b+d`. The complex may be unbounded below. -/
theorem isLE_mapHomologicalComplex_of_injective
    (F : C ⥤ D) [F.Additive] (d : ℕ)
    (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (I : CochainComplex C ℤ) [∀ i : ℤ, Injective (I.X i)]
    (b : ℤ) (hI : I.IsLE b) :
    CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (b + (d : ℤ)) := by
  letI := hI
  apply (CochainComplex.isLE_iff _ _).2
  intro k hk
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let a : ℤ := k - ((d + 1 : ℕ) : ℤ)
  let J : CochainComplex C ℤ := I⟦a⟧
  letI (i : ℤ) : Injective (J.X i) := by
    change Injective (I.X (i + a))
    infer_instance
  have hJ : ∀ i : ℤ, 0 < i → J.ExactAt i := by
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hb : b < i + a := by dsimp only [a]; omega
    exact (I.isZero_of_isLE b (i + a) hb).of_iso (I.shiftHomologyIso a i)
  let R := CochainComplex.injectiveResolutionOfExactPositiveDegrees J hJ
  have hderived : IsZero ((F.rightDerived (d + 1)).obj (J.cycles 0)) :=
    hF (d + 1) (by omega) (J.cycles 0)
  have hnonnegative :
      IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).homology
        (d + 1)) :=
    (R.isoRightDerivedObj F (d + 1)).isZero_iff.mp hderived
  let M : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  rw [CochainComplex.injectiveResolutionOfExactPositiveDegrees_cocomplex] at hnonnegative
  change IsZero ((M.restriction ComplexShape.embeddingUpNat).homology (d + 1)) at hnonnegative
  let e : (M.restriction ComplexShape.embeddingUpNat).homology (d + 1) ≅
      M.homology (d + 1 : ℕ) :=
    M.restrictionHomologyIso ComplexShape.embeddingUpNat d (d + 1) (d + 2)
      (by simp) (by simp) (i' := (d : ℤ)) (j' := (d + 1 : ℕ)) (k' := (d + 2 : ℕ))
      rfl rfl rfl (by simp) (by simp [add_assoc])
  have hM : IsZero (M.homology (d + 1 : ℕ)) := e.isZero_iff.mp hnonnegative
  let FI : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let eMap : M ≅ FI⟦a⟧ :=
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).app I
  have hshift : IsZero ((FI⟦a⟧).homology (d + 1 : ℕ)) :=
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (d + 1 : ℕ)).mapIso
      eMap).isZero_iff.mp hM
  have hdegree : (((d + 1 : ℕ) : ℤ) + a) = k := by dsimp only [a]; omega
  have hresult := (FI.shiftHomologyIso a (d + 1 : ℕ)).isZero_iff.mp hshift
  simpa only [hdegree] using hresult

/-- With finite upper cohomological dimension, applying `F` to an acyclic
integer complex of injectives is acyclic, even without a lower bound. -/
theorem acyclic_mapHomologicalComplex_of_injective
    (F : C ⥤ D) [F.Additive] (d : ℕ)
    (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (I : CochainComplex C ℤ) [∀ i : ℤ, Injective (I.X i)]
    (hI : I.Acyclic) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).Acyclic := by
  intro k
  let b : ℤ := k - (d : ℤ) - 1
  have hbound : I.IsLE b :=
    (CochainComplex.isLE_iff I b).2 (fun i _ => hI i)
  letI := isLE_mapHomologicalComplex_of_injective F d hF I b hbound
  exact CochainComplex.exactAt_of_isLE _ (b + (d : ℤ)) k (by dsimp only [b]; omega)

omit [HasInjectiveResolutions C] in
private lemma quasiIso_iff_mappingCone_acyclic {I J : CochainComplex C ℤ}
    (f : I ⟶ J) : QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  have h := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic C] at h
  have hq := HomotopyCategory.quotient_map_mem_quasiIso_iff f
  change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ↔ QuasiIso f at hq
  change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ↔
    HomotopyCategory.subcategoryAcyclic C
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone f)) at h
  exact hq.symm.trans (h.trans
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _))

/-- Finite cohomological dimension makes an additive functor preserve
quasi-isomorphisms between unbounded integer complexes of injectives.
The source complexes need not be bounded below or K-injective. -/
theorem quasiIso_mapHomologicalComplex_of_injective
    (F : C ⥤ D) [F.Additive] (d : ℕ)
    (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    {I J : CochainComplex C ℤ}
    [∀ i : ℤ, Injective (I.X i)] [∀ i : ℤ, Injective (J.X i)]
    (f : I ⟶ J) (hf : QuasiIso f) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  letI (i : ℤ) : Injective ((CochainComplex.mappingCone f).X i) :=
    Injective.of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm
      inferInstance
  have hcone : (CochainComplex.mappingCone f).Acyclic :=
    (quasiIso_iff_mappingCone_acyclic f).1 hf
  have himage := F.acyclic_mapHomologicalComplex_of_injective d hF
    (CochainComplex.mappingCone f) hcone
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso f F
  have hmapped :
      (CochainComplex.mappingCone
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).Acyclic := by
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) i).mapIso
      e).isZero_iff.mp ((himage i).isZero_homology)
  exact (quasiIso_iff_mappingCone_acyclic
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).2 hmapped

/-- If the ordinary right-derived functors of an additive `F` vanish above
`d` and the class of an integer complex of injectives `I` has cohomology at
most `b`, then the class of termwise `F(I)` has cohomology at most `b+d` in
the canonical derived-category t-structure. No lower bound on `I` is required. -/
theorem isLE_Q_mapHomologicalComplex_of_injective
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (d : ℕ)
    (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (I : CochainComplex C ℤ) [∀ i : ℤ, Injective (I.X i)]
    (b : ℤ) (hI : (DerivedCategory.Q.obj I).IsLE b) :
    (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).IsLE
      (b + (d : ℤ)) := by
  apply (DerivedCategory.isLE_Q_obj_iff _ _).2
  exact isLE_mapHomologicalComplex_of_injective F d hF I b
    ((DerivedCategory.isLE_Q_obj_iff I b).1 hI)

section Plus

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- If the ordinary right-derived functors of an additive `F` vanish above
`d`, a bounded-below derived object `K` with cohomology at most `b` is sent
by the native `R⁺F` to cohomology at most `b+d`. Its injective representative
and genuine derived-unit comparison are constructed from enough injectives
in the source abelian category. -/
theorem isLE_rightDerivedFunctorPlus
    (F : C ⥤ D) [F.Additive] (d : ℕ)
    (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (K : DerivedCategory.Plus C) (b : ℤ) (hK : K.IsLE b) :
    (F.rightDerivedFunctorPlus.obj K).IsLE (b + (d : ℤ)) := by
  letI := hK
  obtain ⟨a, ha⟩ := K.property
  letI : K.IsGE a := ⟨ha.ge⟩
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K a
  let IP : CochainComplex.Plus C := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  let I : CochainComplex C ℤ := IP.obj
  letI (i : ℤ) : Injective (I.X i) := by
    change Injective ((InjectiveObject.ι C).obj (L.obj.X i))
    infer_instance
  letI : (DerivedCategory.Plus.Q.obj IP).IsLE b :=
    DerivedCategory.Plus.TStructure.t.isLE_of_iso e.symm b
  have hI : I.IsLE b := by
    apply (DerivedCategory.isLE_Q_obj_iff I b).1
    change (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj IP)).IsLE b
    infer_instance
  letI : CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (b + (d : ℤ)) :=
    isLE_mapHomologicalComplex_of_injective F d hF I b hI
  have hsource :
      (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj IP)).IsLE (b + (d : ℤ)) := by
    apply (DerivedCategory.Plus.isLE_ι_obj_iff _ _).1
    change (DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).IsLE (b + (d : ℤ))
    infer_instance
  letI := hsource
  have hunit : IsIso (F.rightDerivedFunctorPlusUnit.app IP) := by
    dsimp only [IP]
    infer_instance
  letI := hunit
  let eRF : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj IP) ≅
      F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app IP) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso eRF (b + (d : ℤ))

end Plus

end CategoryTheory.Functor
