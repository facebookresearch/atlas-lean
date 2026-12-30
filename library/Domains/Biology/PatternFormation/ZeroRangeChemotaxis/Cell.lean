/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Energy

import Mathlib.Tactic

/-!
# Cells of the lattice in the torus

Each point of the torus lies in the cell of one lattice site; averages over the lattice are
integrals over the torus of functions of the cell.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d N : ℕ}

section Circle

/-- Representative in `[0, 1)` of a point of the circle of circumference `1`. -/
noncomputable def rep01 (t : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t).val

private theorem rep01_mem (t : AddCircle (1 : ℝ)) : rep01 t ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 t).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩

private theorem coe_rep01 (t : AddCircle (1 : ℝ)) : ((rep01 t : ℝ) : AddCircle (1 : ℝ)) = t :=
  AddCircle.coe_equivIco

private theorem rep01_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : rep01 (x : AddCircle (1 : ℝ)) = x := by
  have h : x ∈ Ico (0 : ℝ) (0 + 1) := by rwa [zero_add]
  rw [rep01, AddCircle.equivIco_coe_eq h]

private theorem measurable_rep01 : Measurable rep01 :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- Index `j` of the cell `[j / N, (j + 1) / N)` of the circle that contains the point `t`. -/
noncomputable def cell1 (N : ℕ) [NeZero N] (t : AddCircle (1 : ℝ)) : Fin N :=
  ⟨⌊(N : ℝ) * rep01 t⌋₊, by
    have h := rep01_mem t
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    rw [Nat.floor_lt (mul_nonneg hN.le h.1)]
    exact mul_lt_of_lt_one_right hN h.2⟩

variable [NeZero N]

private theorem measurable_cell1 : Measurable (cell1 N) := by
  refine measurable_to_countable' fun j => ?_
  have h1 : cell1 N ⁻¹' {j} = (fun t => ⌊(N : ℝ) * rep01 t⌋₊) ⁻¹' {j.val} := by
    ext t
    simp [cell1, Fin.ext_iff]
  rw [h1]
  exact (Nat.measurable_floor.comp (measurable_rep01.const_mul _)) (measurableSet_singleton _)

private theorem volume_cell1 (j : Fin N) :
    (volume : Measure (AddCircle (1 : ℝ))) (cell1 N ⁻¹' {j}) = ENNReal.ofReal (1 / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 := (UnitAddCircle.measurePreserving_mk 0).measure_preimage
    (measurable_cell1 (N := N) (measurableSet_singleton j)).nullMeasurableSet
  rw [← h1, Measure.restrict_apply ((AddCircle.measurable_mk')
    (measurable_cell1 (measurableSet_singleton j)))]
  have hj : ((j.val : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast j.isLt
  have h2 : ((fun x : ℝ => (x : AddCircle (1 : ℝ))) ⁻¹' (cell1 N ⁻¹' {j}) ∩ Ioc (0 : ℝ) (0 + 1))
      =ᵐ[volume] Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 ∧ x ≠ 1 := by
      rw [ae_iff]
      refine measure_mono_null (t := {0, 1}) (fun x hx => ?_)
        ((Set.toFinite {(0 : ℝ), 1}).measure_zero _)
      simp only [mem_ofPred_eq, not_and_or, not_not] at hx
      simpa using hx
    filter_upwards [h0] with x hx
    change ((x : AddCircle (1 : ℝ)) ∈ cell1 N ⁻¹' {j} ∧ x ∈ Ioc (0 : ℝ) (0 + 1)) ↔
      x ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)
    have key : x ∈ Ico (0 : ℝ) 1 → ((x : AddCircle (1 : ℝ)) ∈ cell1 N ⁻¹' {j} ↔
        x ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) := by
      intro hx01
      have h3 : 0 ≤ (N : ℝ) * x := mul_nonneg hN.le hx01.1
      simp only [cell1, mem_preimage, mem_singleton_iff, Fin.ext_iff, rep01_coe hx01, mem_Ico]
      rw [Nat.floor_eq_iff h3, div_le_iff₀' hN, lt_div_iff₀' hN]
    constructor
    · rintro ⟨h3, h4⟩
      rw [zero_add] at h4
      exact (key ⟨h4.1.le, lt_of_le_of_ne h4.2 hx.2⟩).1 h3
    · intro h3
      have h4 : x ∈ Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) h3.1, h3.2.trans_le hj⟩
      refine ⟨(key h4).2 h3, lt_of_le_of_ne h4.1 (Ne.symm hx.1), ?_⟩
      rw [zero_add]
      exact h4.2.le
  rw [measure_congr h2, Real.volume_Ico]
  congr 1
  ring

private theorem abs_rep01_sub_cell1_le (t : AddCircle (1 : ℝ)) :
    |rep01 t - ((cell1 N t).val : ℝ) / N| ≤ 1 / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h0 : 0 ≤ (N : ℝ) * rep01 t := mul_nonneg hN.le (rep01_mem t).1
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * rep01 t)
  have h3 : rep01 t - ((cell1 N t).val : ℝ) / N =
      ((N : ℝ) * rep01 t - (⌊(N : ℝ) * rep01 t⌋₊ : ℝ)) / N := by
    simp only [cell1]
    field_simp
  rw [h3, abs_of_nonneg (div_nonneg (by linarith) hN.le)]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

end Circle

section Torus

variable [NeZero N]

/-- Lattice site `x` whose cell `∏_i [x_i / N, (x_i + 1) / N)` contains the point `u`. -/
noncomputable def cell (N : ℕ) [NeZero N] (u : Torus d) : Site d N := fun i => cell1 N (u i)

/-- The map `cell N` from the torus to the lattice is measurable. -/
theorem measurable_cell : Measurable (cell N : Torus d → Site d N) :=
  .of_eval fun i => measurable_cell1.comp (measurable_pi_apply i)

private theorem torusVolume_cell (x : Site d N) :
    torusVolume d (cell N ⁻¹' {x}) = ENNReal.ofReal (1 / (N : ℝ) ^ d) := by
  have h1 : (cell N ⁻¹' {x} : Set (Torus d)) = Set.pi univ fun i => cell1 N ⁻¹' {x i} := by
    ext u
    simp [cell, funext_iff]
  have := isProbabilityMeasure_circle
  rw [h1, torusVolume, Measure.pi_pi]
  simp only [volume_cell1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [div_pow, one_pow]

/-- The integral of a function of the cell is the average of the function over the lattice. -/
theorem integral_comp_cell (h : Site d N → ℝ) :
    ∫ u, h (cell N u) ∂torusVolume d = (∑ x, h x) / (N : ℝ) ^ d := by
  have h1 : ∫ x, h x ∂((torusVolume d).map (cell N)) = ∫ u, h (cell N u) ∂torusVolume d :=
    integral_map measurable_cell.aemeasurable (measurable_of_countable h).aestronglyMeasurable
  have : IsProbabilityMeasure ((torusVolume d).map (cell N : Torus d → Site d N)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_cell.aemeasurable).2 inferInstance
  rw [← h1, integral_fintype (Integrable.of_finite), Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, Measure.map_apply measurable_cell (measurableSet_singleton x),
    torusVolume_cell, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

private theorem norm_mFourier_sub_one_le (k : Fin d → ℤ) (u : Torus d) :
    ‖mFourier k u - 1‖ ≤ ∑ i, ‖fourier (k i) (u i) - 1‖ := by
  have key : ∀ s : Finset (Fin d), ‖(∏ i ∈ s, fourier (k i) (u i)) - 1‖ ≤
      ∑ i ∈ s, ‖fourier (k i) (u i) - 1‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have e : fourier (k i) (u i) * ∏ j ∈ s, fourier (k j) (u j) - 1 =
          fourier (k i) (u i) * ((∏ j ∈ s, fourier (k j) (u j)) - 1) +
            (fourier (k i) (u i) - 1) := by ring
      rw [e, add_comm ‖fourier (k i) (u i) - 1‖]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul, norm_fourier_apply, one_mul]
      exact ih
  exact key Finset.univ

/-- A mode changes by at most `(∑ i, 2 π |k i|) / N` from `u` to the lattice point of its cell. -/
theorem abs_mode_sub_mode_cell_le (k : Fin d → ℤ) (σ : Bool) (u : Torus d) :
    |mode k σ u - mode k σ (siteEmbed (cell N u))| ≤ (∑ i, 2 * π * |(k i : ℝ)|) / N := by
  have h1 := abs_mode_add_sub_le k σ (siteEmbed (cell N u)) (u - siteEmbed (cell N u))
  rw [add_sub_cancel] at h1
  refine h1.trans ((norm_mFourier_sub_one_le _ _).trans ?_)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : (u - siteEmbed (cell N u)) i =
      ((rep01 (u i) - ((cell1 N (u i)).val : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, coe_rep01]
    rfl
  rw [h2]
  refine (norm_fourier_coe_sub_one_le _ _).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (abs_rep01_sub_cell1_le (N := N) (u i))
    (show 0 ≤ 2 * π * |(k i : ℝ)| by positivity)
  refine h3.trans (le_of_eq ?_)
  ring

/-- The distance of a point to the lattice point of its cell is at most `1 / N`. -/
theorem dist_siteEmbed_cell_le (u : Torus d) : dist (siteEmbed (cell N u)) u ≤ 1 / N := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [dist_comm, dist_eq_norm]
  have h2 : u i - siteEmbed (cell N u) i =
      ((rep01 (u i) - ((cell1 N (u i)).val : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, coe_rep01]
    rfl
  rw [h2]
  refine le_trans ?_ (abs_rep01_sub_cell1_le (N := N) (u i))
  exact QuotientAddGroup.norm_mk_le_norm

end Torus

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
