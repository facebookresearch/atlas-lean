/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
meta import Lean.Elab.Tactic.Omega

/-!
# Right-derived lower truncation maps and cohomology edges

The lower-truncation projection `K → τ^{≥n}K` gives natural maps after
applying `R⁺F` and after taking cohomology. The inclusion
`H^n(K)[-n] → τ^{≥n}K` induces an isomorphism on degree-`n` cohomology
of the right-derived images, since `R⁺F` preserves lower cohomological bounds.

For a left exact `F`, the degree-zero unit identifies the right-derived
cohomology of a single cohomology object with `F(H^n(K))`. Together these
maps give `H^n(R⁺F(K)) → F(H^n(K))`. This is the vertical, or derived-index-zero,
edge of the cohomological spectral sequence: the vertical index is the
cohomology degree of `K`.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
* The Stacks Project, "Derived Categories", revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`.
-/

@[expose] public section

noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- The inclusion `H^n(K)[-n] → τ^{≥n}K` is obtained from the one-step truncation
comparison and the upper-truncation inclusion. -/
def homologyToTruncGE (n : ℤ) :
    homologyFunctor C n ⋙ singleFunctor C n ⟶ TStructure.t.truncGE n :=
  (truncGELTIsoHomologyFunctorCompSingleFunctor n).inv ≫
    Functor.whiskerRight (TStructure.t.truncLTι (n + 1)) (TStructure.t.truncGE n) ≫
      (TStructure.t.truncGE n).leftUnitor.hom

@[simp]
theorem homologyToTruncGE_app (n : ℤ) (K : Plus C) :
    (homologyToTruncGE (C := C) n).app K =
      (truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K ≫
        (TStructure.t.truncGE n).map ((TStructure.t.truncLTι (n + 1)).app K) := by
  simp only [homologyToTruncGE, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app]
  simpa only [Functor.id_obj, Functor.comp_obj, Category.assoc] using
    (Category.comp_id
      ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K ≫
        (TStructure.t.truncGE n).map ((TStructure.t.truncLTι (n + 1)).app K)))

/-- The inclusion of the single cohomology object is natural in `K`. -/
@[reassoc]
theorem homologyToTruncGE_naturality (n : ℤ) {K L : Plus C} (f : K ⟶ L) :
    (singleFunctor C n).map ((homologyFunctor C n).map f) ≫
        (homologyToTruncGE (C := C) n).app L =
      (homologyToTruncGE (C := C) n).app K ≫ (TStructure.t.truncGE n).map f :=
  (homologyToTruncGE (C := C) n).naturality f

/-- The inclusion of `H^n(K)[-n]` induces an isomorphism on degree-`n` cohomology. -/
theorem homologyToTruncGE_isIso_homologyMap (n : ℤ) (K : Plus C) :
    IsIso ((homologyFunctor C n).map ((homologyToTruncGE (C := C) n).app K)) := by
  let u := (TStructure.t.truncLTι (n + 1)).app K
  have hLT : IsIso ((homologyFunctor C n).map u) :=
    isIso_homologyMap_truncLTι_app (n + 1) n (by omega) K
  have := hLT
  have hGE : IsIso ((homologyFunctor C n).map ((TStructure.t.truncGE n).map u)) :=
    (NatIso.isIso_map_iff (truncGECompHomologyFunctorIso n n le_rfl) u).1 hLT
  have := hGE
  rw [homologyToTruncGE_app, Functor.map_comp]
  infer_instance

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- `R⁺F` applied to the lower truncation `τ^{≥n}`. -/
abbrev rightDerivedFunctorPlusTruncGE (n : ℤ) :
    DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙ F.rightDerivedFunctorPlus

/-- The image under `R⁺F` of the lower-truncation projection `K → τ^{≥n}K`. -/
def rightDerivedFunctorPlusVerticalTruncation (n : ℤ) :
    F.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlusTruncGE n :=
  whiskerRight ((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n)
    F.rightDerivedFunctorPlus

/-- The component is `R⁺F` applied to the lower-truncation projection. -/
@[simp]
theorem rightDerivedFunctorPlusVerticalTruncation_app (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusVerticalTruncation n).app K =
      F.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) := rfl

/-- The lower-truncation maps are natural in the input derived object. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalTruncation_naturality (n : ℤ)
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlus.map f ≫ (F.rightDerivedFunctorPlusVerticalTruncation n).app L =
      (F.rightDerivedFunctorPlusVerticalTruncation n).app K ≫
        F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f) :=
  (F.rightDerivedFunctorPlusVerticalTruncation n).naturality f

/-- Degree-`q` cohomology of the lower-truncation map after applying `R⁺F`. -/
def rightDerivedFunctorPlusVerticalTruncationHomology (n q : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q ⟶
      F.rightDerivedFunctorPlusTruncGE n ⋙ DerivedCategory.Plus.homologyFunctor D q :=
  whiskerRight (F.rightDerivedFunctorPlusVerticalTruncation n)
    (DerivedCategory.Plus.homologyFunctor D q)

/-- Degree-`n` right-derived cohomology of an object placed in degree `n`. -/
abbrev rightDerivedFunctorPlusSingleHomology (n : ℤ) : C ⥤ D :=
  (DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus) ⋙
    DerivedCategory.Plus.homologyFunctor D n

/-- An object placed in degree `n` is the degree-zero object shifted by `-n`; the canonical
derived shift comparison identifies its degree-`n` cohomology with degree zero. -/
def rightDerivedFunctorPlusSingleHomologyIsoZero (n : ℤ) :
    F.rightDerivedFunctorPlusSingleHomology n ≅
      F.rightDerivedFunctorPlusSingleHomology 0 := by
  exact Functor.associator _ _ _ ≪≫
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      F.rightDerivedFunctorPlus 0 n n (zero_add n) ≪≫
        (Functor.associator _ _ _).symm

/-- The degree-`n` single-object comparison respects every coefficient morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleHomologyIsoZero_naturality (n : ℤ)
    {A B : C} (f : A ⟶ B) :
    (F.rightDerivedFunctorPlusSingleHomology n).map f ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app B =
      (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app A ≫
        (F.rightDerivedFunctorPlusSingleHomology 0).map f :=
  (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.naturality f

/-- If a degree-`n` object maps to an object with cohomology in degrees at least `n`
and induces an isomorphism in degree `n`, applying `R⁺F` retains that isomorphism.
The cone has cohomology in degrees at least `n + 1`. -/
theorem rightDerivedFunctorPlus_isIso_homologyMap_from_single
    (n : ℤ) {X Y : DerivedCategory.Plus C} [X.IsGE n] [X.IsLE n] [Y.IsGE n]
    (f : X ⟶ Y) [IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f)) := by
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  let T := Pretriangulated.Triangle.mk f g h
  let TC := (DerivedCategory.Plus.ι (C := C)).mapTriangle.obj T
  have hTC : TC ∈ distTriang (DerivedCategory C) :=
    (DerivedCategory.Plus.ι (C := C)).map_distinguished T hT
  have hZ : (DerivedCategory.Plus.ι.obj Z).IsGE (n + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have he := DerivedCategory.HomologySequence.exact₃ TC hTC i (i + 1) rfl
    apply he.isZero_X₂
    · by_cases hin : i < n
      · exact (DerivedCategory.Plus.ι.obj Y).isZero_of_isGE n i hin |>.eq_of_src _ _
      · have hie : i = n := by omega
        subst i
        have : IsIso ((DerivedCategory.homologyFunctor C n).map TC.mor₁) := by
          change IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)
          infer_instance
        apply (cancel_epi ((DerivedCategory.homologyFunctor C n).map TC.mor₁)).1
        simp only [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ TC hTC,
          Functor.map_zero, comp_zero]
    · by_cases hi₁ : i + 1 = n
      · let P (q : ℤ) := IsIso ((DerivedCategory.homologyFunctor C q).map TC.mor₁)
        have hP : P n := by
          change IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)
          infer_instance
        have : IsIso ((DerivedCategory.homologyFunctor C (i + 1)).map TC.mor₁) :=
          Eq.mpr (congrArg P hi₁) hP
        apply (cancel_mono ((DerivedCategory.homologyFunctor C (i + 1)).map TC.mor₁)).1
        simpa only [zero_comp] using
          DerivedCategory.HomologySequence.δ_comp TC hTC i (i + 1) rfl
      · by_cases hin : i + 1 < n
        · exact (DerivedCategory.Plus.ι.obj X).isZero_of_isGE n (i + 1) hin |>.eq_of_tgt _ _
        · have hni : n < i + 1 := by omega
          exact (DerivedCategory.Plus.ι.obj X).isZero_of_isLE n (i + 1) hni |>.eq_of_tgt _ _
  have hZPlus : Z.IsGE (n + 1) := (DerivedCategory.Plus.isGE_ι_obj_iff Z (n + 1)).1 hZ
  have := hZPlus
  have hRZ := F.rightDerivedFunctorPlus_obj_isGE Z (n + 1)
  have := hRZ
  let R := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let TD := R.mapTriangle.obj T
  have hTD : TD ∈ distTriang (DerivedCategory D) := R.map_distinguished T hT
  have hZero : IsZero ((DerivedCategory.homologyFunctor D n).obj TD.obj₃) :=
    (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj Z)).isZero_of_isGE
      (n + 1) n (by omega)
  have hZeroPrev : IsZero ((DerivedCategory.homologyFunctor D (n - 1)).obj TD.obj₃) :=
    (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj Z)).isZero_of_isGE
      (n + 1) (n - 1) (by omega)
  have : Epi ((DerivedCategory.homologyFunctor D n).map TD.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff TD hTD n).2
      (hZero.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor D n).map TD.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff TD hTD (n - 1) n (by omega)).2
      (hZeroPrev.eq_of_src _ _)
  change IsIso ((DerivedCategory.homologyFunctor D n).map TD.mor₁)
  exact isIso_of_mono_of_epi _

/-- Applying `R⁺F` to `H^n(K)[-n] → τ^{≥n}K` induces an isomorphism
on degree-`n` cohomology. -/
def rightDerivedFunctorPlusSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K)) := by
  let u := (DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K
  have : ((DerivedCategory.Plus.homologyFunctor C n ⋙
      DerivedCategory.Plus.singleFunctor C n).obj K).IsGE n := by
    dsimp only [Functor.comp_obj]
    infer_instance
  have : ((DerivedCategory.Plus.homologyFunctor C n ⋙
      DerivedCategory.Plus.singleFunctor C n).obj K).IsLE n := by
    dsimp only [Functor.comp_obj]
    infer_instance
  have : IsIso ((DerivedCategory.Plus.homologyFunctor C n).map u) :=
    DerivedCategory.Plus.homologyToTruncGE_isIso_homologyMap n K
  have : IsIso ((DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map u)) :=
    F.rightDerivedFunctorPlus_isIso_homologyMap_from_single n u
  exact asIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map u))

/-- The comparison map is degree-`n` cohomology of `R⁺F` applied to the
single-cohomology inclusion. -/
@[simp]
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K)) := rfl

/-- The degree-`n` cohomology comparison is natural in the input derived object. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (F.rightDerivedFunctorPlusSingleHomology n).map
        ((DerivedCategory.Plus.homologyFunctor C n).map f) ≫
      (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n L).hom =
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f)) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let S := DerivedCategory.Plus.homologyFunctor C n ⋙ DerivedCategory.Plus.singleFunctor C n
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  change P.map (S.map f) ≫ P.map ((DerivedCategory.Plus.homologyToTruncGE n).app L) =
    P.map ((DerivedCategory.Plus.homologyToTruncGE n).app K) ≫ P.map ((t.truncGE n).map f)
  exact (P.map_comp _ _).symm.trans
    ((P.congr_map ((DerivedCategory.Plus.homologyToTruncGE n).naturality f)).trans
      (P.map_comp _ _))

/-- The edge from `H^n(R⁺F(K))` to `H^n(R⁺F(H^n(K)[-n]))` factors
through the lower truncation of `K`. -/
def rightDerivedFunctorPlusVerticalEdgeToSingle (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      (F.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  (DerivedCategory.Plus.homologyFunctor D n).map
      ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).inv

/-- Composing the edge with the single-to-truncation comparison gives
cohomology of `R⁺F` applied to the truncation projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdgeToSingle_comp
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) := by
  simp only [rightDerivedFunctorPlusVerticalEdgeToSingle, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The edge to the derived single cohomology object is natural in `K`. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdgeToSingle_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdgeToSingle n L =
      F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  let a := (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f)
  let b := (F.rightDerivedFunctorPlusSingleHomology n).map
    ((DerivedCategory.Plus.homologyFunctor C n).map f)
  let c := (DerivedCategory.Plus.homologyFunctor D n).map
    (F.rightDerivedFunctorPlus.map
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f))
  let vK := (DerivedCategory.Plus.homologyFunctor D n).map
    ((F.rightDerivedFunctorPlusVerticalTruncation n).app K)
  let vL := (DerivedCategory.Plus.homologyFunctor D n).map
    ((F.rightDerivedFunctorPlusVerticalTruncation n).app L)
  let eK := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K
  let eL := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n L
  have hπ : a ≫ vL = vK ≫ c :=
    (F.rightDerivedFunctorPlusVerticalTruncationHomology n n).naturality f
  have hη : b ≫ eL.hom = eK.hom ≫ c :=
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality n f
  apply (cancel_mono eL.hom).1
  calc
    _ = a ≫ vL := by
      rw [Category.assoc, rightDerivedFunctorPlusVerticalEdgeToSingle_comp]
    _ = vK ≫ c := hπ
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ eK.hom) ≫ c :=
      congrArg (fun q => q ≫ c) (F.rightDerivedFunctorPlusVerticalEdgeToSingle_comp n K).symm
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (eK.hom ≫ c) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (b ≫ eL.hom) :=
      congrArg (fun q => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ q) hη.symm
    _ = _ := (Category.assoc _ _ _).symm

section LeftExact

variable [PreservesFiniteLimits F]

/-- The single object placed in degree `n` has degree-`n` right-derived cohomology
identified with the underived left-exact functor. The comparison goes through the
degree-zero comparison induced by the singleton unit, followed by `R⁰F ≅ F`. -/
def rightDerivedFunctorPlusSingleHomologyIsoSelf (n : ℤ) :
    F.rightDerivedFunctorPlusSingleHomology n ≅ F :=
  F.rightDerivedFunctorPlusSingleHomologyIsoZero n ≪≫
    Functor.associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
      (DerivedCategory.Plus.homologyFunctor D 0) ≪≫
        F.rightDerivedFunctorPlusSingleZeroIso ≪≫ F.rightDerivedZeroIsoSelf

/-- For a left exact functor, the vertical cohomology edge is
`H^n(R⁺F(K)) → F(H^n(K))`. -/
def rightDerivedFunctorPlusVerticalEdge (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
    (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
      ((DerivedCategory.Plus.homologyFunctor C n).obj K)

/-- The cohomology edge factors through the lower truncation and the
single-object comparison induced by the singleton unit. -/
theorem rightDerivedFunctorPlusVerticalEdge_eq (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusVerticalEdge n K =
      (DerivedCategory.Plus.homologyFunctor D n).map
          ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).inv ≫
          (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
            ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  unfold rightDerivedFunctorPlusVerticalEdge rightDerivedFunctorPlusVerticalEdgeToSingle
  exact Category.assoc _ _ _

/-- The vertical cohomology edge is natural in the input derived object. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdge_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdge n L =
      F.rightDerivedFunctorPlusVerticalEdge n K ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  let e := F.rightDerivedFunctorPlusSingleHomologyIsoSelf n
  have h₁ := F.rightDerivedFunctorPlusVerticalEdgeToSingle_naturality n f
  have h₂ := e.hom.naturality ((DerivedCategory.Plus.homologyFunctor C n).map f)
  unfold rightDerivedFunctorPlusVerticalEdge
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdgeToSingle n L) ≫
          e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L) :=
      (Category.assoc _ _ _).symm
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f)) ≫
            e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L) :=
      congrArg (fun q => q ≫ e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L)) h₁
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        ((F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f) ≫
            e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L)) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≫
          F.map ((DerivedCategory.Plus.homologyFunctor C n).map f)) :=
      congrArg (fun q => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ q) h₂
    _ = _ := (Category.assoc _ _ _).symm

end LeftExact

end CategoryTheory.Functor
