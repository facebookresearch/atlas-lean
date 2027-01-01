/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Permutation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Positive smooth approximation on each sector

A smooth approximation to the absolute value which fixes zero preserves compact support.
Averaging the result over all labellings then restores exact permutation symmetry.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

variable {k : ℕ}

private def smoothAbs (δ x : ℝ) : ℝ := Real.sqrt (x ^ 2 + δ ^ 2) - δ

private theorem smoothAbs_bounds {δ : ℝ} (h : 0 < δ) (x : ℝ) :
    0 ≤ smoothAbs δ x ∧ smoothAbs δ x ≤ |x| := by
  unfold smoothAbs
  constructor
  · apply sub_nonneg.mpr
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  · apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) h.le]⟩

private theorem smoothAbs_contDiff {δ : ℝ} (h : 0 < δ) : ContDiff ℝ 1 (smoothAbs δ) := by
  unfold smoothAbs
  apply ContDiff.sub _ contDiff_const
  exact ContDiff.sqrt (by fun_prop) (by intro x; positivity)

private theorem positive_approx {u : (Fin k → ℝ) → ℝ} (hu : Integrable u (sector k))
    (hp : ∀ᵐ x ∂sector k, 0 ≤ u x) {ε : ℝ} (he : 0 < ε) :
    ∃ g : (Fin k → ℝ) → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, |u x - g x| ∂sector k) < ε := by
  obtain ⟨f, hc, hd, ha⟩ := MemLp.exist_eLpNorm_sub_le (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    le_rfl (memLp_one_iff_integrable.mpr hu) (half_pos he)
  have hf : Integrable f (sector k) := hd.continuous.integrable_of_hasCompactSupport hc
  rw [eLpNorm_one_eq_lintegral_eNorm (hu.sub hf).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hu.sub hf),
    ENNReal.ofReal_le_ofReal_iff (half_pos he).le] at ha
  have he' : (∫ x, |u x - abs (f x)| ∂sector k) < ε := by
    apply lt_of_le_of_lt _ (ha.trans_lt (half_lt_self he))
    apply integral_mono_ae (hu.sub hf.abs).abs (hu.sub hf).norm
    filter_upwards [hp] with x hx
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hx] using
      abs_abs_sub_abs_le_abs_sub (u x) (f x)
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let g (n : ℕ) := smoothAbs (δ n) ∘ f
  have hg (n) : ContDiff ℝ 1 (g n) := (smoothAbs_contDiff (hδ n)).comp (hd.of_le (by simp))
  have hc' (n) : HasCompactSupport (g n) := by
    apply hc.comp_left
    simp [smoothAbs, Real.sqrt_sq (hδ n).le]
  have ht : Tendsto (fun n => ∫ x, |u x - g n x| ∂sector k) atTop
      (𝓝 (∫ x, |u x - abs (f x)| ∂sector k)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| + |f x|)
      (fun n => ((hu.sub ((hg n).continuous.integrable_of_hasCompactSupport
        (hc' n))).abs.aestronglyMeasurable)) (hu.abs.add hf.abs) ?_ ?_
    · intro n
      filter_upwards with x
      have hb := smoothAbs_bounds (hδ n) (f x)
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      exact (abs_of_nonneg hb.1).le.trans hb.2
    · filter_upwards with x
      have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hg' : Tendsto (fun n => g n x) atTop (𝓝 |f x|) := by
        rw [← Real.sqrt_sq_eq_abs (f x)]
        simpa only [g, Function.comp_apply, smoothAbs, zero_pow (by decide : 2 ≠ 0),
          add_zero, sub_zero] using
          (((hlim.pow 2).const_add (f x ^ 2)).sqrt.sub hlim)
      exact (hg'.const_sub _).abs
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he')).exists
  exact ⟨g n, hg n, hc' n, fun x => (smoothAbs_bounds (hδ n) (f x)).1, hn⟩

private def average (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ e : Equiv.Perm (Fin k), g (x ∘ e)

private theorem average_symm (g : (Fin k → ℝ) → ℝ) (e : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    average g (x ∘ e) = average g x := by
  unfold average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun π : Equiv.Perm (Fin k) => g (x ∘ π))

private theorem average_smooth {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ContDiff ℝ 1 (average g) ∧ HasCompactSupport (average g) := by
  let f (e : Equiv.Perm (Fin k)) (x : Fin k → ℝ) := g (x ∘ e)
  have hd (e) : ContDiff ℝ 1 (f e) := hg.comp (f := fun x => x ∘ e)
    (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) (e i))
  have hs (e) : HasCompactSupport (f e) :=
    hc.comp_homeomorph (Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).symm
  constructor
  · exact contDiff_const.mul (ContDiff.sum (s := Finset.univ) (f := f) (fun e _ => hd e))
  · have hc' : HasCompactSupport (∑ e, f e) := HasCompactSupport.finset_sum (fun e _ => hs e)
    have hf : average g = (fun _ => (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹) * ∑ e, f e := by
      ext x
      simp [average, f]
    rw [hf]
    exact hc'.mul_left

private theorem average_error {u g : (Fin k → ℝ) → ℝ} (hu : Integrable u (sector k))
    (hs : ∀ e : Equiv.Perm (Fin k), ∀ᵐ x ∂sector k, u (x ∘ e) = u x)
    (hg : Integrable g (sector k)) (ha : Integrable (average g) (sector k)) :
    (∫ x, |u x - average g x| ∂sector k) ≤ ∫ x, |u x - g x| ∂sector k := by
  let c : ℝ := Fintype.card (Equiv.Perm (Fin k))
  have hc : 0 < c := by unfold c; positivity
  let f (e : Equiv.Perm (Fin k)) (x : Fin k → ℝ) := |u (x ∘ e) - g (x ∘ e)|
  have hi (e) : Integrable (f e) (sector k) :=
    (sector_permute e).integrable_comp_of_integrable (hu.sub hg).abs
  have he (e) : (∫ x, f e x ∂sector k) = ∫ x, |u x - g x| ∂sector k :=
    integral_permute e (fun x => |u x - g x|)
  have hm : (∫ x, c⁻¹ * ∑ e, f e x ∂sector k) = ∫ x, |u x - g x| ∂sector k := by
    rw [integral_const_mul, integral_finsetSum _ (fun e _ => hi e)]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hc.ne' _
  refine le_trans ?_ hm.le
  refine integral_mono_ae (hu.sub ha).abs
    ((integrable_finsetSum _ (fun e _ => hi e)).const_mul c⁻¹) ?_
  filter_upwards [eventually_all.mpr hs] with x hx
  have hsplit : u x - average g x = c⁻¹ * ∑ e : Equiv.Perm (Fin k), (u (x ∘ e) - g (x ∘ e)) := by
    simp only [hx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_sub]
    rw [inv_mul_cancel_left₀ hc.ne']
    rfl
  change |u x - average g x| ≤ c⁻¹ * ∑ e, f e x
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Every integrable function on a sector that is nonnegative and symmetric almost everywhere
can be approximated in the integral of absolute error by everywhere nonnegative, symmetric,
compactly supported continuously differentiable functions on the full coordinate space. -/
public theorem smooth_sector_approx {u : (Fin k → ℝ) → ℝ} (hu : Integrable u (sector k))
    (hp : ∀ᵐ x ∂sector k, 0 ≤ u x)
    (hs : ∀ e : Equiv.Perm (Fin k), ∀ᵐ x ∂sector k, u (x ∘ e) = u x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : (Fin k → ℝ) → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ (e : Equiv.Perm (Fin k)) x, g (x ∘ e) = g x) ∧ (∫ x, |u x - g x| ∂sector k) < ε := by
  obtain ⟨g, hg, hc, hp', he'⟩ := positive_approx hu hp he
  obtain ⟨ha, hca⟩ := average_smooth hg hc
  refine ⟨average g, ha, hca, fun x => ?_, average_symm g, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hp' _)
  · exact (average_error hu hs (hg.continuous.integrable_of_hasCompactSupport hc)
      (ha.continuous.integrable_of_hasCompactSupport hca)).trans_lt he'

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
