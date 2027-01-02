/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskEvaluation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous evaluation in the Dirichlet integral

Subtract one evaluation kernel before completing the square against a sum of kernels.
This retains the dependence on pairwise distances between all the evaluation points.
-/

public section

open Set Metric MeasureTheory Real
open scoped ComplexConjugate

namespace Complex

local notation "D" => closedBall (0 : ℂ) 1
local notation "μ" => volume.restrict D

private lemma diskLp {f : ℂ → ℂ} (hf : ContinuousOn f D) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact
    (isCompact_closedBall _ _).measure_lt_top⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_closedBall) C
    ((ae_restrict_mem measurableSet_closedBall).mono hC)

private lemma disk_inner {f g : ℂ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = (∫ z in D, conj (f z) * g z).re := by
  rw [L2.inner_def]
  simp_rw [real_inner_eq_re_inner ℂ]
  rw [integral_re (L2.integrable_inner _ _)]
  change Complex.re _ = _
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
  rw [hz, hz', RCLike.inner_apply, mul_comm]

private lemma disk_norm_sq {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z in D, ‖f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

private lemma young_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (K : ι → E) (w x : E) {p : ℝ} (hp : 0 < p) :
    ∑ i, inner ℝ (K i) x ≤ ∑ i, inner ℝ (K i) w +
      p * (∑ i, ∑ j, inner ℝ (K i) (K j)) +
        (‖x‖ ^ 2 - 2 * inner ℝ w x + inner ℝ w w) / (4 * p) := by
  let V := ∑ i, K i
  have h := sq_nonneg ‖(2 * p) • V - (x - w)‖
  rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * p), mul_pow, norm_sub_sq_real, real_inner_comm w x,
    ← real_inner_self_eq_norm_sq V] at h
  unfold V at h
  simp only [sum_inner, inner_sum] at h
  rw [Finset.sum_comm] at h
  rw [real_inner_self_eq_norm_sq]
  field_simp
  linarith

/-- Let `G` be analytic on a neighborhood of the closed unit disk with `G 0 = 0`. Write `E` for
the area integral of `‖G'(z)‖²` over that disk divided by `π`, and put
`L(a,b) = -log ‖1 - conj a * b‖`. For a finite family `u` with `‖u i‖ < 1` for every `i`,
`‖w‖ < 1`, and `p > 0`, the sum of `Re G(u i)` is at most
`(∑ i, L(w,u i)) + p (∑ i, ∑ j, L(u j,u i)) + (E - 2 Re G(w) + L(w,w)) / (4p)`. -/
theorem sum_re_le_dirichlet_energy {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G D) (h0 : G 0 = 0)
    {ι : Type*} [Fintype ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ < 1) {w : ℂ} (hw : ‖w‖ < 1)
    {p : ℝ} (hp : 0 < p) :
    ∑ i, (G (u i)).re ≤ (∑ i, -Real.log ‖1 - conj w * u i‖) +
      p * (∑ i, ∑ j, -Real.log ‖1 - conj (u j) * u i‖) +
        ((∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π - 2 * (G w).re -
          Real.log ‖1 - conj w * w‖) / (4 * p) := by
  let k (v z : ℂ) := conj v / (1 - conj v * z)
  have hk (v : ℂ) (hv : ‖v‖ < 1) : MemLp (k v) 2 μ := by
    apply diskLp
    refine continuousOn_const.div (by fun_prop) ?_
    intro z hz
    have h : ‖conj v * z‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt hv
    exact sub_ne_zero.mpr fun e => by rw [← e, norm_one] at h; exact lt_irrefl _ h
  let K (v : ℂ) (hv : ‖v‖ < 1) := (hk v hv).toLp (k v)
  let x := (diskLp hG.deriv.continuousOn).toLp (deriv G)
  have he (v : ℂ) (hv : ‖v‖ < 1) : inner ℝ (K v hv) x = π * (G v).re := by
    unfold K x
    rw [disk_inner]
    simp only [k, map_div₀, map_sub, map_one, map_mul, conj_conj,
      integral_deriv_kernel hG hv, h0, sub_zero, real_smul, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero]
  have hkk (v t : ℂ) (hv : ‖v‖ < 1) (ht : ‖t‖ < 1) :
      inner ℝ (K v hv) (K t ht) = π * -Real.log ‖1 - conj t * v‖ := by
    unfold K
    rw [disk_inner]
    simp only [k, map_div₀, map_sub, map_one, map_mul, conj_conj,
      integral_kernel_mul_kernel hv ht, real_smul, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, neg_re, log_re]
  have hx : ‖x‖ ^ 2 = ∫ z in D, ‖deriv G z‖ ^ 2 := disk_norm_sq _
  have h := young_gram (fun i => K (u i) (hu i)) (K w hw) x hp
  simp only [he, hkk, hx, ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ pi_pos
  convert h using 1
  field_simp
  ring

end Complex
