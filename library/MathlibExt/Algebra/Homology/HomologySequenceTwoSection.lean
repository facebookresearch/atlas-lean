/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Two-sections and two-torsion connecting morphisms

The connecting morphism of a short exact sequence of complexes is killed
by two whenever the last map has a genuine chain two-section, or the first
map has a genuine chain two-retraction. The proof uses the boundary
annihilation identities and the homology maps of those displayed chain
maps. In module coefficients that invert two, the connecting morphism is
zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uI uR vR

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- A chain two-section of the last map annihilates twice the connecting morphism.

\(g\circ\chi=2\,\mathrm{id}\Longrightarrow2\partial=0\).

Source: derived here. -/
theorem δ_two_eq_zero_of_two_section (χ : S.X₃ ⟶ S.X₂)
    (hχ : χ ≫ S.g = (2 : ℕ) • (𝟙 S.X₃)) (i j : I) (hij : c.Rel i j) :
    (2 : ℕ) • hS.δ i j hij = 0 := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ i) hχ
  simp only [HomologicalComplex.homologyMap_comp, two_nsmul,
    HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id] at h
  calc
    (2 : ℕ) • hS.δ i j hij =
        (𝟙 (S.X₃.homology i) + 𝟙 (S.X₃.homology i)) ≫ hS.δ i j hij := by
          rw [two_nsmul, add_comp, Category.id_comp]
    _ = (HomologicalComplex.homologyMap χ i ≫
        HomologicalComplex.homologyMap S.g i) ≫ hS.δ i j hij := by rw [h]
    _ = HomologicalComplex.homologyMap χ i ≫
        (HomologicalComplex.homologyMap S.g i ≫ hS.δ i j hij) := by
          rw [Category.assoc]
    _ = 0 := by rw [hS.comp_δ i j hij, comp_zero]

/-- A chain two-retraction of the first map annihilates twice the connecting morphism.

\(r\circ f=2\,\mathrm{id}\Longrightarrow2\partial=0\).

Source: derived here. -/
theorem δ_two_eq_zero_of_two_retraction (r : S.X₂ ⟶ S.X₁)
    (hr : S.f ≫ r = (2 : ℕ) • (𝟙 S.X₁)) (i j : I) (hij : c.Rel i j) :
    (2 : ℕ) • hS.δ i j hij = 0 := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ j) hr
  simp only [HomologicalComplex.homologyMap_comp, two_nsmul,
    HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id] at h
  calc
    (2 : ℕ) • hS.δ i j hij =
        hS.δ i j hij ≫ (𝟙 (S.X₁.homology j) + 𝟙 (S.X₁.homology j)) := by
          rw [two_nsmul, comp_add, Category.comp_id]
    _ = hS.δ i j hij ≫ (HomologicalComplex.homologyMap S.f j ≫
        HomologicalComplex.homologyMap r j) := by rw [h]
    _ = (hS.δ i j hij ≫ HomologicalComplex.homologyMap S.f j) ≫
        HomologicalComplex.homologyMap r j := by rw [Category.assoc]
    _ = 0 := by rw [hS.δ_comp i j hij, zero_comp]

section ModuleCoefficients

variable {R : Type uR} [CommRing R]
  {T : ShortComplex (HomologicalComplex (ModuleCat.{vR} R) c)} (hT : T.ShortExact)

/-- A module-coefficient two-section makes the connecting map zero when two is a unit.

\(g\circ\chi=2\,\mathrm{id},\ 2\in R^\times\Longrightarrow\partial=0\).

Source: derived here. -/
theorem δ_eq_zero_of_two_section_unit (χ : T.X₃ ⟶ T.X₂)
    (hχ : χ ≫ T.g = (2 : ℕ) • (𝟙 T.X₃))
    (u : Rˣ) (hu : (u : R) = 2) (i j : I) (hij : c.Rel i j) : hT.δ i j hij = 0 := by
  have h := hT.δ_two_eq_zero_of_two_section χ hχ i j hij
  rw [two_nsmul] at h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := congrArg (fun φ : T.X₃.homology i ⟶ T.X₁.homology j => φ x) h
  change hT.δ i j hij x + hT.δ i j hij x = 0 at e
  have e2 : (2 : R) • hT.δ i j hij x = 0 := by simpa only [two_smul] using e
  have hi : (↑u⁻¹ : R) * (2 : R) = 1 := by rw [← hu]; simp
  change hT.δ i j hij x = 0
  calc
    hT.δ i j hij x = (↑u⁻¹ : R) • ((2 : R) • hT.δ i j hij x) := by
      rw [smul_smul, hi, one_smul]
    _ = 0 := by rw [e2, smul_zero]

end ModuleCoefficients

end CategoryTheory.ShortComplex.ShortExact
