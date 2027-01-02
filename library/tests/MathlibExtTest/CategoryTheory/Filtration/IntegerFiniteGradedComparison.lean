/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import MathlibExt.CategoryTheory.Filtration.SplitBiproduct
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.FinCases

/-!
# An integer coefficient with one identity grade and one failed grade

The original native filtration is `0 ⟶ ℤ ⟶ ℤ ⊞ ℤ`. Its two cokernel grades
have nonzero original unit classes, read as `1` by the native quotient charts.
The coefficient is the actual biproduct map with summands multiplication by
two and the identity. Its upper grade is the identity, while the lower class
is read as `2`; its lower grade and underlying map are not isomorphisms.

The failure is detected by the original first biproduct projection: no image
can have first coordinate `1`. A second coefficient with summands minus the
identity and the identity proves both finite graded conditions from the
actual native charts and then applies the finite comparison theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.FilteredObject CategoryTheory.FilteredObject.SplitBiproduct

namespace MathlibExtTest.IntegerFiniteGradedComparison

abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

abbrev F : FilteredObject (ModuleCat ℤ) (Fin 3) := filteredObject Z Z

/-- The original first-grade class is the actual quotient projection of `1`. -/
abbrev lowerClass : ↥(gradedPiece (C := ModuleCat ℤ) lowerArrow F) :=
  (cokernel.π (F.filtration.diagram.map lowerArrow)).hom (1 : ℤ)

/-- The original second-grade class uses the actual second-summand inclusion and quotient. -/
abbrev upperClass : ↥(gradedPiece (C := ModuleCat ℤ) upperArrow F) :=
  ((biprod.inr : Z ⟶ F.X) ≫ cokernel.π (F.filtration.diagram.map upperArrow)).hom (1 : ℤ)

/-- The original first quotient class is read as the integer unit. -/
theorem lowerClass_read : (lowerGradeIso Z Z).hom lowerClass = 1 := by
  let π : Z ⟶ gradedPiece lowerArrow F := cokernel.π (F.filtration.diagram.map lowerArrow)
  let e := (lowerGradeIso Z Z).hom
  have hπ : π ≫ e = 𝟙 Z := lowerGradeIso_π Z Z
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hπ
  change e.hom (π.hom (1 : ℤ)) = (1 : ℤ)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

/-- The original second quotient class is read as the integer unit. -/
theorem upperClass_read : (upperGradeIso Z Z).hom upperClass = 1 := by
  let π : F.X ⟶ gradedPiece upperArrow F := cokernel.π (F.filtration.diagram.map upperArrow)
  let e := (upperGradeIso Z Z).hom
  let ι : Z ⟶ F.X := biprod.inr
  have hπ : π ≫ e = (biprod.snd : F.X ⟶ Z) := upperGradeIso_π Z Z
  have h : (ι ≫ π) ≫ e = 𝟙 Z :=
    Eq.trans (Category.assoc ι π e)
      (Eq.trans (congrArg (fun f : F.X ⟶ Z => ι ≫ f) hπ) (biprod.inr_snd (X := Z) (Y := Z)))
  change e.hom ((ι ≫ π).hom (1 : ℤ)) = (1 : ℤ)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h

private theorem nonzero_of_read_one {V : ModuleCat ℤ} (r : V ⟶ Z) (z : V)
    (hz : r z = 1) : z ≠ 0 := by
  intro h
  have hzero : r.hom (0 : V) = (0 : ℤ) := r.hom.map_zero
  have hone : r.hom z = (1 : ℤ) := hz
  exact zero_ne_one (hzero.symm.trans ((congrArg r.hom h).symm.trans hone))

/-- The original first graded piece contains a nonzero class. -/
theorem lowerClass_nonzero : lowerClass ≠ 0 := by
  exact nonzero_of_read_one _ _ lowerClass_read

/-- The original second graded piece contains a nonzero class. -/
theorem upperClass_nonzero : upperClass ≠ 0 := by
  exact nonzero_of_read_one _ _ upperClass_read

/-- The coefficient on the first integer summand is its actual scalar linear map. -/
def two : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- The first summand coefficient has its literal integer value. -/
theorem two_apply (z : ℤ) : two z = 2 * z := by
  change (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) z) = (2 : ℤ) * z
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

/-- The original first summand coefficient is nonzero. -/
theorem two_ne_zero : two ≠ 0 := by
  intro h
  have hh : two (1 : ℤ) = (0 : ℤ) :=
    congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  have hbad : (2 : ℤ) * 1 = 0 := (two_apply (1 : ℤ)).symm.trans hh
  omega

/-- The integer unit is absent from the image of the first summand coefficient. -/
theorem two_not_epi : ¬ Epi two := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective two).1 h (1 : ℤ)
  have hbad : (2 : ℤ) * (z : ℤ) = 1 := (two_apply z).symm.trans hz
  omega

/-- The original underlying coefficient is multiplication by two on only the first summand. -/
abbrev doubled : F ⟶ F := SplitBiproduct.map two (𝟙 Z)

/-- The nonzero original first grade is read as two after the coefficient map. -/
theorem doubled_lower_read :
    (lowerGradeIso Z Z).hom (((gradedPieceFunctor lowerArrow).map doubled) lowerClass) = 2 := by
  let A : ModuleCat ℤ := (gradedPieceFunctor lowerArrow).obj F
  let g : A ⟶ A := (gradedPieceFunctor lowerArrow).map doubled
  let e : A ⟶ Z := (lowerGradeIso Z Z).hom
  have hn : g ≫ e = e ≫ two := lowerGradeIso_naturality two (𝟙 Z)
  have hg : (g ≫ e).hom lowerClass = e.hom (g.hom lowerClass) :=
    congrArg (fun f : A →ₗ[ℤ] ℤ => f lowerClass) (ModuleCat.hom_comp g e)
  have he : (e ≫ two).hom lowerClass = two.hom (e.hom lowerClass) :=
    congrArg (fun f : A →ₗ[ℤ] ℤ => f lowerClass) (ModuleCat.hom_comp e two)
  have hread : e.hom (g.hom lowerClass) = two.hom (e.hom lowerClass) :=
    Eq.trans hg.symm (Eq.trans (congrArg (fun f : A ⟶ Z => f.hom lowerClass) hn) he)
  have hone : e.hom lowerClass = (1 : ℤ) := lowerClass_read
  change e.hom (g.hom lowerClass) = (2 : ℤ)
  exact Eq.trans hread (Eq.trans (congrArg two.hom hone)
    ((two_apply (1 : ℤ)).trans (mul_one (2 : ℤ))))

/-- The second graded coefficient is the identity on the actual quotient. -/
theorem doubled_upper_identity : (gradedPieceFunctor upperArrow).map doubled = 𝟙 _ := by
  let e := (upperGradeIso Z Z).hom
  have hn : (gradedPieceFunctor upperArrow).map doubled ≫ e = e ≫ 𝟙 Z :=
    upperGradeIso_naturality two (𝟙 Z)
  apply (cancel_mono e).1
  exact Eq.trans hn (Eq.trans (Category.comp_id e) (Category.id_comp e).symm)

/-- The original second unit class is fixed by the coefficient. -/
theorem doubled_upper_class_fixed :
    ((gradedPieceFunctor upperArrow).map doubled) upperClass = upperClass := by
  let A : ModuleCat ℤ := (gradedPieceFunctor upperArrow).obj F
  let g : A ⟶ A := (gradedPieceFunctor upperArrow).map doubled
  have hid : g = 𝟙 A := doubled_upper_identity
  have hunit : (𝟙 A : A ⟶ A).hom upperClass = upperClass :=
    ModuleCat.id_apply A upperClass
  change g.hom upperClass = upperClass
  exact (congrArg (fun f : A ⟶ A => f.hom upperClass) hid).trans hunit

/-- The missing first graded isomorphism is an actual obstruction in this example. -/
theorem doubled_lower_not_isIso : ¬ IsIso ((gradedPieceFunctor lowerArrow).map doubled) := by
  intro h
  let A : ModuleCat ℤ := (gradedPieceFunctor lowerArrow).obj F
  let g : A ⟶ A := (gradedPieceFunctor lowerArrow).map doubled
  let e : A ⟶ Z := (lowerGradeIso Z Z).hom
  haveI : IsIso g := h
  haveI : IsIso e := (lowerGradeIso Z Z).isIso_hom
  have hn : g ≫ e = e ≫ two := lowerGradeIso_naturality two (𝟙 Z)
  have hge : Epi (g ≫ e) := epi_comp' (IsIso.epi_of_iso g) (IsIso.epi_of_iso e)
  haveI : Epi (e ≫ two) := hn ▸ hge
  exact two_not_epi (epi_of_epi e two)

/-- The native first biproduct projection retains the literal doubled coordinate. -/
theorem doubled_fst (z : F.X) :
    (biprod.fst : F.X ⟶ Z) (doubled.hom z) = 2 * (biprod.fst : F.X ⟶ Z) z := by
  let π : F.X ⟶ Z := biprod.fst
  have hf : doubled.hom ≫ π = π ≫ two := biprod.map_fst two (𝟙 Z)
  have hread : π.hom (doubled.hom.hom z) = two.hom (π.hom z) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : F.X ⟶ Z => f.hom z) hf
  change π.hom (doubled.hom.hom z) = (2 : ℤ) * π.hom z
  exact hread.trans (two_apply (π.hom z))

/-- The original underlying coefficient is nonzero. -/
theorem doubled_hom_ne_zero : doubled.hom ≠ 0 := by
  intro h
  let ι : Z ⟶ F.X := biprod.inl
  let π : F.X ⟶ Z := biprod.fst
  have hf : doubled.hom ≫ π = π ≫ two := biprod.map_fst two (𝟙 Z)
  have hread : ι ≫ doubled.hom ≫ π = two :=
    Eq.trans (congrArg (fun f => ι ≫ f) hf)
      (Eq.trans (Category.assoc ι π two).symm
        (Eq.trans (congrArg (fun f => f ≫ two) (biprod.inl_fst (X := Z) (Y := Z)))
          (Category.id_comp two)))
  have hzero : (0 : F.X ⟶ F.X) ≫ π = (0 : F.X ⟶ Z) := zero_comp
  have hπ : ι ≫ (0 : F.X ⟶ Z) = (0 : Z ⟶ Z) := comp_zero
  have hreadZero : ι ≫ doubled.hom ≫ π = 0 :=
    Eq.trans (congrArg (fun f : F.X ⟶ F.X => ι ≫ f ≫ π) h)
      (Eq.trans (congrArg (fun f => ι ≫ f) hzero) hπ)
  exact two_ne_zero (hread.symm.trans hreadZero)

/-- The original first-unit vector is absent from the underlying coefficient image. -/
theorem doubled_hom_not_epi : ¬ Epi doubled.hom := by
  intro h
  let ι : Z ⟶ F.X := biprod.inl
  let π : F.X ⟶ Z := biprod.fst
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective doubled.hom).1 h (ι.hom (1 : ℤ))
  have hι : ι ≫ π = 𝟙 Z := biprod.inl_fst (X := Z) (Y := Z)
  have hread : π.hom (ι.hom (1 : ℤ)) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hι
  have hfst : π.hom (doubled.hom.hom z) = π.hom (ι.hom (1 : ℤ)) := congrArg π.hom hz
  have hd : π.hom (doubled.hom.hom z) = (2 : ℤ) * π.hom z := doubled_fst z
  let y : ℤ := π.hom z
  have hbad : (2 : ℤ) * y = 1 := hd.symm.trans (hfst.trans hread)
  omega

/-- An identity upper grade cannot replace the failed lower graded condition. -/
theorem doubled_hom_not_isIso : ¬ IsIso doubled.hom := by
  intro h
  letI := h
  exact doubled_hom_not_epi inferInstance

/-- Minus the identity is an actual integer-summand isomorphism. -/
def negativeIso : Z ≅ Z where
  hom := -𝟙 Z
  inv := -𝟙 Z
  hom_inv_id := by rw [Preadditive.neg_comp_neg, Category.id_comp]
  inv_hom_id := by rw [Preadditive.neg_comp_neg, Category.id_comp]

abbrev negative : F ⟶ F := SplitBiproduct.map (-𝟙 Z) (𝟙 Z)

/-- Both actual finite graded conditions follow from the native summand charts. -/
theorem negative_all_finite_grades : ∀ k : Fin 2,
    IsIso ((gradedPieceFunctor (adjacentChainArrow (𝟭 (Fin 3)) k)).map negative) := by
  haveI : IsIso (-𝟙 Z) := by
    change IsIso negativeIso.hom
    infer_instance
  intro k
  fin_cases k
  · change IsIso ((gradedPieceFunctor lowerArrow).map negative)
    exact lowerMap_isIso (-𝟙 Z) (𝟙 Z)
  · change IsIso ((gradedPieceFunctor upperArrow).map negative)
    exact upperMap_isIso (-𝟙 Z) (𝟙 Z)

/-- The finite comparison theorem earns the original negative coefficient isomorphism. -/
theorem negative_hom_isIso_from_finite_grades : IsIso negative.hom := by
  haveI : IsIso (F.filtration.ι.app ((𝟭 (Fin 3)).obj (Fin.last 2))) := by
    change IsIso ((filteredObject Z Z).filtration.ι.app (2 : Fin 3))
    exact top_isIso Z Z
  exact isIso_hom_of_zero_bottom_full_top_and_finite_grades (n := 2) (𝟭 (Fin 3)) negative
    (bottom_isZero Z Z) (bottom_isZero Z Z) negative_all_finite_grades

end MathlibExtTest.IntegerFiniteGradedComparison
