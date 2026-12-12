/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.HallCurrentForce
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.Mechanics.HallCurrentForce`

Constant fields on a unit cube give nonzero thrust for crossed fields and zero thrust for
parallel fields. A radial electric component distinguishes the axial identity from vector equality.
-/

namespace PhyslibExtTest.Mechanics.HallCurrentForce

open _root_.PhyslibExt.Mechanics.ElectricPropulsion Matrix MeasureTheory

noncomputable section

private abbrev Vec := Fin 3 → ℝ
private abbrev axis : Vec := ![0, 0, 1]
private abbrev magnetic : Vec := ![2, 0, 0]
private abbrev electric (r : ℝ) : Vec := ![r, 0, 6]
private abbrev ion (r : ℝ) : Vec := ![4 * r, 0, 24]
private abbrev drift (r : ℝ) : Vec := (magnetic ⬝ᵥ magnetic)⁻¹ • (electric r ⨯₃ magnetic)
private abbrev current (r : ℝ) : Vec := (-4 : ℝ) • drift r
private abbrev boxMeasure : Measure Vec := volume.restrict (Set.Icc (0 : Vec) 1)

private lemma box_volume : boxMeasure Set.univ = 1 := by
  simp [Real.volume_Icc_pi]

private instance : IsFiniteMeasure boxMeasure := ⟨by rw [box_volume]; exact ENNReal.one_lt_top⟩

private lemma integral_box_const (c : ℝ) : (∫ _ : Vec, c ∂boxMeasure) = c := by
  rw [integral_const, Measure.real, box_volume, ENNReal.toReal_one, one_smul]

private lemma drift_eq (r : ℝ) : drift r = ![0, 3, 0] := by
  ext i
  fin_cases i <;>
    norm_num [drift, magnetic, electric, cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply]

private lemma current_eq (r : ℝ) : current r = ![0, -12, 0] := by
  rw [current, drift_eq]
  norm_num [smul_vec3]

private lemma hall_eq (r : ℝ) : current r ⨯₃ magnetic = ![0, 0, 24] := by
  rw [current_eq, cross_apply]
  norm_num [magnetic]

private lemma electric_ion_eq (r : ℝ) : (4 : ℝ) • electric r = ion r := by
  norm_num [electric, ion]

private lemma axial_ion_eq (r : ℝ) : axis ⬝ᵥ ion r = 24 := by
  norm_num [axis, ion, vec3_dotProduct]

private lemma axial_hall_eq (r : ℝ) : axis ⬝ᵥ (current r ⨯₃ magnetic) = 24 := by
  rw [hall_eq]
  norm_num [axis, vec3_dotProduct]

-- With E = (0,0,6) and B = (2,0,0), E × B = (0,12,0) and |B|² = 4.
-- For q nᵢ = e nₑ = 4 this gives vₑ = (0,3,0), J = (0,-12,0), and J × B = (0,0,24).
-- Unit volume leaves both axial force values at 24. The opposite reaction is -24, with thrust 24.
example : drift 0 = ![0, 3, 0] ∧ current 0 = ![0, -12, 0] ∧
    (∫ _ : Vec, axis ⬝ᵥ ion 0 ∂boxMeasure) = 24 ∧
    (∫ _ : Vec, axis ⬝ᵥ ((4 : ℝ) • electric 0) ∂boxMeasure) = 24 ∧
    (∫ _ : Vec, axis ⬝ᵥ (current 0 ⨯₃ magnetic) ∂boxMeasure) = 24 ∧
    (-24 : ℝ) = -(∫ _ : Vec, axis ⬝ᵥ (current 0 ⨯₃ magnetic) ∂boxMeasure) ∧
    |(-24 : ℝ)| = 24 := by
  refine ⟨drift_eq 0, current_eq 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_box_const, axial_ion_eq]
  · rw [integral_box_const, electric_ion_eq, axial_ion_eq]
  · rw [integral_box_const, axial_hall_eq]
  · rw [integral_box_const, axial_hall_eq]
  · norm_num

-- A radial electric component produces a radial ion force, not a radial Hall force.
example : ion 5 ≠ current 5 ⨯₃ magnetic := by
  intro h
  have h0 := congrFun (h.trans (hall_eq 5)) 0
  norm_num [ion] at h0

private lemma transverse : axis ⬝ᵥ magnetic = 0 := by
  norm_num [axis, magnetic, vec3_dotProduct]

private lemma magnetic_ne_zero : magnetic ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [magnetic] at h0

-- With E = B = (2,0,0), both fields are nonzero, but the drift vanishes.
-- The electric force is radial, so both axial integrals and the resulting axial thrust vanish.
example :
    let ve : Vec := (magnetic ⬝ᵥ magnetic)⁻¹ • (magnetic ⨯₃ magnetic)
    let J : Vec := (-4 : ℝ) • ve
    let Fion := ∫ _ : Vec, axis ⬝ᵥ ((4 : ℝ) • magnetic) ∂boxMeasure
    let Fhall := ∫ _ : Vec, axis ⬝ᵥ (J ⨯₃ magnetic) ∂boxMeasure
    let Fbody := -Fhall
    magnetic ≠ 0 ∧ axis ⬝ᵥ magnetic = 0 ∧ ve = 0 ∧ J = 0 ∧ Fion = 0 ∧ Fhall = 0 ∧
      Fbody = 0 ∧ |Fbody| = 0 := by
  intro ve J Fion Fhall Fbody
  have hDrift : ve = 0 := by simp [ve]
  have hCurrent : J = 0 := by simp [J, hDrift]
  have hIon : Fion = 0 := by
    dsimp only [Fion]
    rw [integral_box_const, dotProduct_smul, transverse, smul_zero]
  have hHall : Fhall = 0 := by
    dsimp only [Fhall]
    rw [integral_box_const, hCurrent]
    simp
  have hBody : Fbody = 0 := by simp [Fbody, hHall]
  exact ⟨magnetic_ne_zero, transverse, hDrift, hCurrent, hIon, hHall, hBody, by simp [hBody]⟩

-- Public API client, including the same axial balance with any radial electric component r.
example (r : ℝ) :
    let Fion := ∫ _ : Vec, axis ⬝ᵥ ion r ∂boxMeasure
    let Felectric := ∫ _ : Vec, axis ⬝ᵥ ((4 : ℝ) • electric r) ∂boxMeasure
    let Fhall := ∫ _ : Vec, axis ⬝ᵥ (current r ⨯₃ magnetic) ∂boxMeasure
    Fion = Felectric ∧ Felectric = Fhall ∧ (-24 : ℝ) = -Fion ∧ (-24 : ℝ) = -Fhall ∧
      |(-24 : ℝ)| = |Fion| := by
  have hAxis : axis ⬝ᵥ axis = 1 := by norm_num [axis, vec3_dotProduct]
  have hIonCharge : (2 : ℝ) * 2 = 4 := by norm_num
  have hElectronCharge : (1 : ℝ) * 4 = 4 := one_mul _
  have hAzimuthal : axis ⬝ᵥ drift r = 0 := by
    rw [drift_eq]
    norm_num [axis, vec3_dotProduct]
  have hBalance : axis ⬝ᵥ ((-4 : ℝ) • electric r + current r ⨯₃ magnetic) = 0 := by
    rw [dotProduct_add, dotProduct_smul, axial_hall_eq]
    norm_num [axis, electric, vec3_dotProduct]
  have hReaction : -24 + (∫ _ : Vec, axis ⬝ᵥ (current r ⨯₃ magnetic) ∂boxMeasure) = 0 := by
    rw [integral_box_const, axial_hall_eq]
    norm_num
  have h := hall_current_axial_force_eq boxMeasure (axis := axis) (E := fun _ => electric r)
    (B := fun _ => magnetic) (ni := fun _ => 2) (ne := fun _ => 4) (q := 2) (e := 1)
    (ionForceDensity := fun _ => ion r) (magnetForce := -24) (bodyForce := -24)
    hAxis (fun _ => transverse) (fun _ => magnetic_ne_zero)
    (fun _ => hIonCharge.trans hElectronCharge.symm)
    (fun _ => by rw [hIonCharge, electric_ion_eq]) (integrable_const _) (fun _ => hAzimuthal)
    (fun _ => by simpa only [hElectronCharge] using hBalance) (integrable_const _)
    (by simpa only [hElectronCharge] using hReaction) rfl
  simpa only [hIonCharge, hElectronCharge] using h

end

end PhyslibExtTest.Mechanics.HallCurrentForce
