/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Basic
public import MathlibExt.Algebra.Homology.CartanEilenberg.Bicomplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public meta import Mathlib.Tactic.NormNum

/-!
# Cartan–Eilenberg coordinates on multiplication by two

The original chain has integer modules in degrees one and zero and
differential multiplication by two. Native projective resolutions of its
boundaries and homology supply the actual `ofResolutions` construction.
An independent lift of one through the term augmentation gives a nonzero
bicomplex input. Its original-degree differential augments to two.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

open scoped ZeroObject

namespace CartanEilenbergOfResolutionsIntegerTests

private abbrev MC := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ

private def term : ℕ → MC
  | 0 => Z
  | 1 => Z
  | _ => 0

private def differential : ∀ n : ℕ, term (n + 1) ⟶ term n
  | 0 => ModuleCat.ofHom (X := Z) (Y := Z) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  | _ => 0

private lemma differential_squared (n : ℕ) :
    differential (n + 1) ≫ differential n = (0 : term ((n + 1) + 1) ⟶ term n) := by
  change (0 : term ((n + 1) + 1) ⟶ term (n + 1)) ≫ differential n = 0
  exact Limits.zero_comp

private abbrev L : ChainComplex MC ℕ := ChainComplex.of term differential differential_squared
private def PB (j : ℕ) : ProjectiveResolution (L.boundaryFrom j) := projectiveResolution _
private def PH (j : ℕ) : ProjectiveResolution (L.homology j) := projectiveResolution _
private def P : CartanEilenbergResolution L := CartanEilenbergResolution.ofResolutions L PB PH

private def generator : (P.termResolution 1).complex.X 0 :=
  Classical.choose
    ((ModuleCat.epi_iff_surjective ((P.termResolution 1).π.f 0)).mp inferInstance (1 : ℤ))

private lemma generator_value : ((P.termResolution 1).π.f 0).hom generator = (1 : ℤ) :=
  Classical.choose_spec
    ((ModuleCat.epi_iff_surjective ((P.termResolution 1).π.f 0)).mp inferInstance (1 : ℤ))

private def verticalImage : (P.termResolution 0).complex.X 0 :=
  ((P.bicomplex.X 0).d 1 0).hom generator

private lemma vertical_value : ((P.termResolution 0).π.f 0).hom verticalImage = (2 : ℤ) := by
  let source : MC := (P.termResolution 1).complex.X 0
  let target : MC := (P.termResolution 0).complex.X 0
  let π₁ : source ⟶ Z := (P.termResolution 1).π.f 0
  let π₀ : target ⟶ Z := (P.termResolution 0).π.f 0
  let f : source ⟶ target := (P.termDifferential 0).f 0
  let v : source ⟶ target := (P.bicomplex.X 0).d 1 0
  let d : Z ⟶ Z := L.d 1 0
  have h := HomologicalComplex.congr_hom (P.termDifferential_comp_π 0) 0
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h
  have hcomp : f ≫ π₀ = π₁ ≫ d := h
  have hv : v = f := P.bicomplex_d₂ 0 0
  have hd : d = (differential 0 : Z ⟶ Z) := ChainComplex.of_d term differential 0
  have hd_value : d.hom (1 : ℤ) = (2 : ℤ) := by
    refine (congrArg (fun k : Z ⟶ Z => k.hom (1 : ℤ)) hd).trans ?_
    change (2 : ℤ) • (1 : ℤ) = (2 : ℤ)
    norm_num
  have hinput : π₁.hom generator = (1 : ℤ) := generator_value
  have hcomp_generator : π₀.hom (f.hom generator) = d.hom (π₁.hom generator) :=
    congrArg (fun k : source ⟶ Z => k.hom generator) hcomp
  have hv_generator : π₀.hom (v.hom generator) = π₀.hom (f.hom generator) :=
    congrArg (fun k : source ⟶ target => π₀.hom (k.hom generator)) hv
  exact hv_generator.trans
    (hcomp_generator.trans ((congrArg (fun x : ℤ => d.hom x) hinput).trans hd_value))

example : P.boundaryResolution 0 = PB 0 :=
  CartanEilenbergResolution.ofResolutions_boundaryResolution L PB PH 0

example : P.homologyResolution 0 = PH 0 :=
  CartanEilenbergResolution.ofResolutions_homologyResolution L PB PH 0

example (a j : ℕ) : (P.bicomplex.X a).X j = (P.termResolution j).complex.X a :=
  P.bicomplex_X a j

example (a j : ℕ) : (P.bicomplex.d (a + 1) a).f j =
    (P.termResolution j).complex.d (a + 1) a := P.bicomplex_d₁ a j

example (a j : ℕ) : (P.bicomplex.X a).d (j + 1) j = (P.termDifferential j).f a :=
  P.bicomplex_d₂ a j

example (a j : ℕ) : Projective ((P.bicomplex.X a).X j) := P.bicomplex_projective a j

example : (P.cyclesShortComplex 0).ShortExact := P.cyclesShortExact 0

example : (P.termShortComplex 0).ShortExact := P.termShortExact 0

example : generator ≠ 0 := by
  intro h
  have hv := generator_value
  rw [h, map_zero] at hv
  have hzero : (0 : ℤ) = 1 := hv
  exact (by decide : (0 : ℤ) ≠ 1) hzero

example : ((P.termResolution 0).π.f 0).hom verticalImage = (2 : ℤ) := vertical_value

example : verticalImage ≠ 0 := by
  intro h
  have hv := vertical_value
  rw [h, map_zero] at hv
  have hzero : (0 : ℤ) = 2 := hv
  exact (by decide : (0 : ℤ) ≠ 2) hzero

example : (P.bicomplex.d 1 0).f 1 ≫ (P.termResolution 1).π.f 0 = 0 := by
  rw [P.bicomplex_d₁]
  exact (P.termResolution 1).complex_d_comp_π_f_zero

end CartanEilenbergOfResolutionsIntegerTests
