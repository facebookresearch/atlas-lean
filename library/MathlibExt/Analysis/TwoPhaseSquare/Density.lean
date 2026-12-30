/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Layers
public import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.MeasureTheory.Covering.HomotheticDifferentiation
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiation on small squares

The square with a specified lower corner is contained in the closed ball of twice the side
length around that corner. A bound on the area ratio suffices for differentiation.
-/

open MeasureTheory Set Filter Topology Function Metric Real
open scoped RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For positive `l`, the open square of side `l` with lower corner `z`, expressed in scaled
coordinates. -/
@[expose] public def patch (z : E) (l : ℝ) : Set E := {x | l⁻¹ • (x - z) ∈ cell}

/-- The inverse image defining a square is open for every real scale. -/
public lemma patch_open (z : E) (l : ℝ) : IsOpen (patch z l) :=
  cell_open.preimage (show Continuous (fun x : E => l⁻¹ • (x - z)) by fun_prop)

/-- The open square of positive side `l` has area `l²`. -/
public lemma patch_volume (z : E) {l : ℝ} (hl : 0 < l) : volume.real (patch z l) = l ^ 2 := by
  have hm : MeasurableSet ((fun x : E => l⁻¹ • x) ⁻¹' cell) :=
    cell_open.measurableSet.preimage (by fun_prop)
  change (volume ((fun x => x - z) ⁻¹' ((fun x : E => l⁻¹ • x) ⁻¹' cell))).toReal = _
  rw [(measurePreserving_sub_right volume z).measure_preimage hm.nullMeasurableSet,
    Measure.addHaar_preimage_smul volume (inv_ne_zero hl.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _), cell_volume, mul_one,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma patch_sub (z : E) {l : ℝ} (hl : 0 < l) :
    patch z l ⊆ closedBall z (2 * l) := by
  intro x hx
  have he := norm_le_of_mem_cell (show l⁻¹ • (x - z) ∈ cell from hx)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_le_iff₀ hl] at he
  simpa [mem_closedBall, dist_eq_norm, mul_comm] using he

/-- All sufficiently small positive squares with corner `z` lie in any neighborhood of `z`. -/
public lemma patch_eventually {z : E} {S : Set E} (h : S ∈ 𝓝 z) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), patch z l ⊆ S := by
  obtain ⟨ε, he, hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))]
    with l hl hlt
  exact (patch_sub z hl).trans ((closedBall_subset_closedBall (by linarith : 2 * l ≤ ε)).trans hsub)

private lemma patch_difference {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : LocallyIntegrable f) : ∀ᵐ z ∂volume, Tendsto
      (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, ‖f x - f z‖) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  have ht : Tendsto (fun l : ℝ => 2 * l) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun l hl => mul_pos (by norm_num) hl⟩
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := Ioi 0))).const_mul (2 : ℝ))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with z hz
  have hlim := (hz (fun _ => z) _ ht (hp.mono fun l hl =>
    mem_closedBall_self (by positivity))).const_mul (4 * π)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity)
    (integral_nonneg fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hp] with l hl
  have hi := (hf.sub (locallyIntegrable_const (f z))).integrableOn_isCompact
    (isCompact_closedBall z (2 * l))
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx =>
      patch_sub z hl hx))
    (by positivity : 0 ≤ (l ^ 2)⁻¹)).trans_eq ?_
  rw [setAverage_eq, smul_eq_mul, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal pi_pos.le, ← mul_assoc]
  congr 1
  field_simp
  ring

open scoped Pointwise in
/-- The average of a locally integrable real function over squares of side `l` with lower
corner `z` tends to its value at almost every `z` as `l` decreases to zero. This is
`HomotheticDifferentiation.ae_tendsto_setAverage_vadd_smul` for the open unit square. -/
public lemma patch_mean {f : E → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ z ∂volume, Tendsto (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, f x) (𝓝[>] 0) (𝓝 (f z)) := by
  have hb : Bornology.IsBounded cell :=
    isBounded_iff_forall_norm_le.mpr ⟨2, fun _ hx => norm_le_of_mem_cell hx⟩
  have hn : cell.Nonempty := nonempty_of_measure_ne_zero (μ := volume) (by simp [cell_volume])
  filter_upwards [HomotheticDifferentiation.ae_tendsto_setAverage_vadd_smul
    cell_open hb hn hf] with z hz
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : 0 < l := hl
  have eq : z +ᵥ l • cell = patch z l := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, mem_smul_set_iff_inv_smul_mem₀ hl'.ne']
    simp only [vadd_eq_add, neg_add_eq_sub, patch, mem_ofPred_eq]
  rw [eq, setAverage_eq, smul_eq_mul, patch_volume z hl']

/-- A square-integrable planar field converges in local square mean to its value at almost
every lower corner of shrinking squares. -/
public lemma patch_sq (g : Lp E 2 (volume : Measure E)) : ∀ᵐ z ∂volume,
    Tendsto (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, ‖g x - g z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hg := Lp.memLp g
  filter_upwards [patch_difference (hg.locallyIntegrable (by norm_num)),
    patch_difference hg.norm.integrable_sq.locallyIntegrable] with z hz hz'
  have ht := hz'.add (hz.const_mul (2 * ‖g z‖))
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _)) ?_ ht
  filter_upwards [show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin] with l hl
  have hfin := (isCompact_closedBall z (2 * l)).measure_lt_top (μ := volume)
  have hi : MemLp (fun _ => g z) 2 (volume.restrict (patch z l)) := by
    have : IsFiniteMeasure (volume.restrict (patch z l)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (patch_sub z hl)).trans_lt hfin⟩
    exact memLp_const _
  have hd := (hg.restrict (patch z l)).sub hi
  have hd' := ((hg.restrict (patch z l)).norm.integrable_sq.sub hi.norm.integrable_sq).norm
  have hdi := ((hg.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const (g z)))
    |>.integrableOn_isCompact (isCompact_closedBall z (2 * l))
  have hdi' := (hdi.mono_set (patch_sub z hl)).norm.const_mul (2 * ‖g z‖)
  simp only [Pi.sub_apply] at hd' hdi'
  rw [mul_left_comm (2 * ‖g z‖), ← mul_add, ← integral_const_mul (2 * ‖g z‖),
    ← integral_add hd' hdi']
  refine mul_le_mul_of_nonneg_left (integral_mono hd.norm.integrable_sq (hd'.add hdi') ?_)
    (by positivity)
  intro x
  simp only [Real.norm_eq_abs]
  have e := abs_real_inner_le_norm (g x - g z) (g z)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at e
  rw [norm_sub_sq_real]
  linarith [neg_le_abs (⟪g x, g z⟫ - ‖g z‖ ^ 2), le_abs_self (‖g x‖ ^ 2 - ‖g z‖ ^ 2)]

end MathlibExt.Analysis.TwoPhaseSquare
