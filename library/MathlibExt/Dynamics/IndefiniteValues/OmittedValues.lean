/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TernaryForms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gaps in the integer values of a ternary form

Scaling by integer squares converts an omitted interval to a one-sided gap
at zero. This condition passes to limits of integral changes of basis. It
cannot hold throughout a closed ray of the standard pencil in a fixed
invertible frame.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- The integer values of `A`, multiplied by `τ`, avoid the open unit interval. -/
def Omits (τ : ℝ) (A : M3) : Prop :=
  ∀ z : Z3, τ * quadForm A (realCol z) ∉ Set.Ioo 0 1

/-- Matrices whose integer values multiplied by `τ` avoid `(0,1)` form a closed set. -/
theorem isClosed_omits (τ : ℝ) : IsClosed {A : M3 | Omits τ A} := by
  simp only [Omits, Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  exact isOpen_Ioo.isClosed_compl.preimage
    (show Continuous (fun A : M3 => τ * quadForm A (realCol z)) by unfold quadForm; fun_prop)

/-- A gap for integer values persists under an integral change of frame. -/
theorem Omits.change {τ : ℝ} {A g : M3} (h : Omits τ A) (hg : Change g) :
    Omits τ (pull A g) := by
  intro z
  obtain ⟨w, hw⟩ := hg.column z
  rw [quadForm_congr, hw]
  exact h w

/-- Homogeneity of the ternary polynomial, by `QuadraticMap.map_smul`
applied to `Matrix.toQuadraticForm'`. -/
theorem value_smul (A : M3) (r : ℝ) (x : V3) :
    quadForm A (r • x) = r ^ 2 * quadForm A x := by
  simpa only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', quadForm, smul_eq_mul, sq] using A.toQuadraticForm'.map_smul r x

/-- For positive mesh `u`, rounding to the nearest grid point costs
strictly less than `u`, by `abs_sub_round`. -/
private theorem nearest_grid (x : ℝ) {u : ℝ} (hu : 0 < u) :
    |x - u * round (x / u)| < u := by
  have he : x - u * round (x / u) = u * (x / u - round (x / u)) := by
    rw [mul_sub, mul_div_cancel₀ _ hu.ne']
  rw [he, abs_mul, abs_of_pos hu]
  nlinarith [mul_le_mul_of_nonneg_left (abs_sub_round (x / u)) hu.le]

/-- Every neighborhood of a real vector of finite dimension contains a
positive multiple of an integer column. -/
theorem integer_direction {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (h : S ∈ nhds x) : ∃ (u : ℝ) (z : Fin n → ℤ), 0 < u ∧ u • (fun i => (z i : ℝ)) ∈ S := by
  obtain ⟨u, hu, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨u, fun i => round (x i / u), hu, hs ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact (pi_norm_lt_iff hu).mpr fun i => nearest_grid (x i) hu

/-- If the integer values of a ternary matrix are not dense, some nonzero
real multiple of these values avoids `(0,1)`. -/
theorem omits_of_not_dense {A : M3}
    (h : ¬ Dense (Set.range fun z : Z3 => quadForm A (realCol z))) :
    ∃ τ : ℝ, τ ≠ 0 ∧ Omits τ A := by
  unfold Dense at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (subset_closure ⟨0, by simp [quadForm, realCol, dotProduct]⟩)
  let S := closure (Set.range fun z : Z3 => quadForm A (realCol z))
  have hc : Continuous fun r : ℝ => r ^ 2 * x := by fun_prop
  have hn : Sᶜ ∈ nhds ((1 : ℝ) ^ 2 * x) :=
    isClosed_closure.isOpen_compl.mem_nhds (by simpa [S] using hx)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt hn)
  refine ⟨x⁻¹ / ε ^ 2, by positivity, fun z hz => ?_⟩
  let y := quadForm A (realCol z)
  have hzy : y / x / ε ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    convert hz using 1
    unfold y
    ring
  have hpos : 0 < y / x := by simpa using (lt_div_iff₀ (sq_pos_of_pos hε)).mp hzy.1
  have hlt : y / x < ε ^ 2 := by simpa using (div_lt_iff₀ (sq_pos_of_pos hε)).mp hzy.2
  let u := Real.sqrt (y / x)
  have hu : 0 < u := Real.sqrt_pos.mpr hpos
  have hu' : u < ε := (Real.sqrt_lt' hε).mpr hlt
  let d := round (1 / u)
  have hm : u * d ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, dist_comm, Real.dist_eq]
    exact (nearest_grid 1 hu).trans hu'
  apply he hm
  apply subset_closure
  refine ⟨d • z, ?_⟩
  change quadForm A (realCol (d • z)) = (u * d) ^ 2 * x
  rw [show realCol (d • z) = (d : ℝ) • realCol z by ext; simp [realCol], value_smul,
    mul_pow, show u ^ 2 = y / x from Real.sq_sqrt hpos.le]
  unfold y
  field_simp

private theorem opposite_column {σ : ℝ} (hσ : σ ≠ 0) {g : M3} (hg : g.det ≠ 0) :
    ∃ z : Z3, σ * quadForm J (g.mulVec (realCol z)) < 0 ∧ g.mulVec (realCol z) 2 ≠ 0 := by
  let x : V3 := ![-σ,0,1]
  have hc : Continuous fun v => σ * quadForm J (g.mulVec v) := by unfold quadForm; fun_prop
  have hd : Continuous fun v => g.mulVec v 2 := by fun_prop
  have he : g.mulVec (g⁻¹.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg),
      Matrix.one_mulVec]
  have hn : {v | σ * quadForm J (g.mulVec v) < 0 ∧ g.mulVec v 2 ≠ 0} ∈
      nhds (g⁻¹.mulVec x) := by
    apply ((isOpen_lt hc continuous_const).inter (isOpen_ne_fun hd continuous_const)).mem_nhds
    change σ * quadForm J (g.mulVec (g⁻¹.mulVec x)) < 0 ∧ g.mulVec (g⁻¹.mulVec x) 2 ≠ 0
    rw [he, standard_value]
    simp [x]
    nlinarith [sq_pos_of_ne_zero hσ]
  obtain ⟨u, z, hu, hv⟩ := integer_direction hn
  change σ * quadForm J (g.mulVec (u • realCol z)) < 0 ∧ g.mulVec (u • realCol z) 2 ≠ 0 at hv
  rw [Matrix.mulVec_smul, value_smul, mul_left_comm, Pi.smul_apply, smul_eq_mul] at hv
  exact ⟨z, neg_of_mul_neg_right hv.1 (sq_nonneg _), right_ne_zero_of_mul hv.2⟩

/-- In any invertible frame, the pullbacks of `pencil b` for `σb ≥ 0` cannot
all omit the same scaled interval when `σ` and `τ` are both nonzero. -/
theorem not_omits_ray {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) {g : M3} (hg : g.det ≠ 0) :
    ¬ ∀ b : ℝ, 0 ≤ σ * b → Omits τ (pull (pencil b) g) := by
  intro h
  obtain ⟨z, hq, hz⟩ := opposite_column hσ hg
  let v := g.mulVec (realCol z)
  let q := quadForm J v
  have hq' : q ≠ 0 := right_ne_zero_of_mul hq.ne
  have he : τ * q ∉ Set.Ioo (0 : ℝ) 1 := by
    have h0 := h 0 (by simp) z
    rw [quadForm_congr] at h0
    exact h0
  have hpos : 0 ≤ 1 - (1 / 2) / (τ * q) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hτ hq') with hn | hp
    · linarith [div_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) hn.le]
    · have h1 : 1 ≤ τ * q := not_lt.mp fun hlt => he ⟨hp, hlt⟩
      exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  let b := -q * (1 - (1 / 2) / (τ * q)) / (v 2) ^ 2
  have hb : 0 ≤ σ * b := by
    rw [show σ * b = -(σ * q) * (1 - (1 / 2) / (τ * q)) / (v 2) ^ 2 by unfold b; ring]
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr hq.le) hpos) (sq_nonneg _)
  apply h b hb z
  rw [quadForm_congr, pencil_value]
  change τ * (2 * v 0 * v 2 - v 1 ^ 2 + b * v 2 ^ 2) ∈ _
  rw [← standard_value, show quadForm J v = q from rfl]
  change v 2 ≠ 0 at hz
  have hh : τ * (q + b * v 2 ^ 2) = 1 / 2 := by
    unfold b
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
    field_simp
    ring
  rw [hh]
  constructor <;> norm_num

end MathlibExt.Dynamics.IndefiniteValues
