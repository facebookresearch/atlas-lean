/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A continuous integrable function with arbitrarily high spikes

Choose the widths after the heights: the mass of each tent is bounded by a term of a fixed
geometric series, regardless of its central value. Local finiteness preserves continuity.
-/

public section

open Set Function Filter Topology MeasureTheory
open scoped NNReal

namespace Real

private noncomputable def radius (a : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  (1/2 : ℝ)^n / (4 * (1 + a n))

private theorem radius_pos (a : ℕ → ℝ≥0) (n : ℕ) : 0 < radius a n := by
  unfold radius
  positivity

private theorem radius_le (a : ℕ → ℝ≥0) (n : ℕ) : radius a n ≤ 1/4 := by
  unfold radius
  apply (div_le_iff₀ (by positivity)).mpr
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) (n := n)
  nlinarith [(a n).coe_nonneg]

private noncomputable def tent (a : ℕ → ℝ≥0) (n : ℕ) (x : ℝ) : ℝ :=
  a n * max 0 (1 - |x - n| / radius a n)

private theorem tent_cont (a : ℕ → ℝ≥0) (n : ℕ) : Continuous (tent a n) := by
  unfold tent
  fun_prop

private theorem tent_nn (a : ℕ → ℝ≥0) (n : ℕ) (x : ℝ) : 0 ≤ tent a n x := by
  unfold tent
  positivity

private theorem tent_le (a : ℕ → ℝ≥0) (n : ℕ) (x : ℝ) : tent a n x ≤ a n := by
  have h := div_nonneg (abs_nonneg (x - n)) (radius_pos a n).le
  exact mul_le_of_le_one_right (a n).coe_nonneg (max_le zero_le_one (by linarith))

private theorem tent_zero (a : ℕ → ℝ≥0) {n : ℕ} {x : ℝ} (h : radius a n ≤ |x - n|) :
    tent a n x = 0 := by
  have hd := (one_le_div (radius_pos a n)).mpr h
  simp [tent, max_eq_left (sub_nonpos.mpr hd)]

private theorem tent_support (a : ℕ → ℝ≥0) (n : ℕ) :
    support (tent a n) ⊆ Icc ((n : ℝ) - radius a n) (n + radius a n) := by
  intro x hx
  have h : |x - n| < radius a n := lt_of_not_ge fun h => hx (tent_zero a h)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  exact ⟨by linarith, by linarith⟩

private theorem tent_local (a : ℕ → ℝ≥0) : LocallyFinite (fun n => support (tent a n)) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 2)
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (finite_lt_nat N).subset ?_⟩
  rintro n ⟨y, hy, hy'⟩
  have hlo := (tent_support a n hy).1
  change y < x + 1 at hy'
  exact Nat.cast_lt.mp (by linarith [radius_le a n] : (n : ℝ) < N)

private theorem tent_int (a : ℕ → ℝ≥0) (n : ℕ) : Integrable (tent a n) :=
  (tent_cont a n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (tent_support a n))

private theorem tent_mass (a : ℕ → ℝ≥0) (n : ℕ) : (∫ x, tent a n x) ≤ (1/2 : ℝ)^n := by
  let K := Icc ((n : ℝ) - radius a n) (n + radius a n)
  have he : (∫ x in K, tent a n x) = ∫ x, tent a n x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      notMem_support.mp (fun h => hx (tent_support a n h))
  rw [← he]
  refine (setIntegral_mono_on (tent_int a n).integrableOn
    (integrableOn_const (μ := volume) (s := K) isCompact_Icc.measure_ne_top)
    measurableSet_Icc (fun x _ => tent_le a n x)).trans ?_
  rw [setIntegral_const, volume_real_Icc_of_le (by linarith [radius_pos a n]), smul_eq_mul]
  have hw : radius a n * (4 * (1 + (a n : ℝ))) = (1/2 : ℝ)^n := by
    unfold radius
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith [radius_pos a n, mul_nonneg (radius_pos a n).le (a n).coe_nonneg]

/-- **A train of triangular spikes with prescribed nonnegative heights.**
For nonnegative real heights $a_n$ indexed by $n\ge0$, let $r_n=2^{-n}/(4(1+a_n))$.
The function at $x\in\mathbb R$ is the sum of $a_n\max(0,1-|x-n|/r_n)$ over all $n$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.10, p. 225; this explicit
construction with prescribed heights is derived here. -/
noncomputable def integrableSpikeTrain (a : ℕ → ℝ≥0) (x : ℝ) : ℝ := ∑' n, tent a n x

/-- **Continuity and integrability of a spike train with prescribed heights.**
For any nonnegative real sequence $a_n$, the triangular spike train is continuous, nonnegative
and Lebesgue integrable on $\mathbb R$. Its values at $n$ and $n+1/2$ are $a_n$ and zero,
respectively, for every natural number $n$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.10, p. 225; the result for
arbitrary prescribed nonnegative heights at the natural numbers is derived here. -/
theorem integrableSpikeTrain_spec (a : ℕ → ℝ≥0) :
    Continuous (integrableSpikeTrain a) ∧ (∀ x, 0 ≤ integrableSpikeTrain a x) ∧
    Integrable (integrableSpikeTrain a) ∧
    ∀ n : ℕ, integrableSpikeTrain a n = a n ∧ integrableSpikeTrain a ((n : ℝ) + 1/2) = 0 := by
  have hfin (x : ℝ) : HasFiniteSupport (fun n => tent a n x) := (tent_local a).point_finite x
  have hcont : Continuous (integrableSpikeTrain a) := by
    convert continuous_finsum (tent_cont a) (tent_local a) using 1
    funext x
    exact tsum_eq_finsum (hfin x)
  have hnn (x : ℝ) : 0 ≤ integrableSpikeTrain a x := tsum_nonneg (fun n => tent_nn a n x)
  have hm : Summable (fun n => ∫ x, tent a n x) := summable_geometric_two.of_nonneg_of_le
    (fun n => integral_nonneg (tent_nn a n)) (tent_mass a)
  refine ⟨hcont, hnn, ⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩, ?_⟩
  · calc
      (∫⁻ x, ENNReal.ofReal ‖integrableSpikeTrain a x‖) =
          ∫⁻ x, ∑' n, ENNReal.ofReal (tent a n x) := by
        apply lintegral_congr
        intro x
        rw [Real.norm_of_nonneg (hnn x)]
        exact ENNReal.ofReal_tsum_of_nonneg (fun n => tent_nn a n x)
          (summable_of_hasFiniteSupport (hfin x))
      _ = ∑' n, ∫⁻ x, ENNReal.ofReal (tent a n x) :=
        lintegral_tsum fun n => (tent_cont a n).measurable.ennreal_ofReal.aemeasurable
      _ = ∑' n, ENNReal.ofReal (∫ x, tent a n x) := by
        congr 1
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (tent_int a n)
          (Eventually.of_forall (tent_nn a n))).symm
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (tent_nn a n)) hm]
        exact ENNReal.ofReal_lt_top
  · intro n
    constructor
    · unfold integrableSpikeTrain
      rw [tsum_eq_single n]
      · simp [tent]
      · intro m hm'
        apply tent_zero
        refine (radius_le a m).trans ?_
        rcases lt_or_gt_of_ne hm' with hm | hm
        · have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - m)]; linarith
        · have hn : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
          rw [abs_of_nonpos (by linarith : (n : ℝ) - m ≤ 0)]; linarith
    · unfold integrableSpikeTrain
      suffices hz : (fun m => tent a m ((n : ℝ) + 1/2)) = fun _ => 0 by
        rw [hz]
        simp
      funext m
      apply tent_zero
      refine (radius_le a m).trans ?_
      rcases le_or_gt m n with h | h
      · have hn : (m : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + 1/2 - m)]; linarith
      · have hn : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith : (n : ℝ) + 1/2 - m ≤ 0)]; linarith

/-- **An unbounded continuous nonnegative function can have a finite improper integral.**
There exists a continuous nonnegative real function which is unbounded above on $[0,\infty)$
and has no finite limit at infinity, yet whose integrals from zero to $b$ tend to a finite
real number as $b\to\infty$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.10, p. 225; continuity and
nonnegativity on the entire real line are derived here for this witness. -/
theorem exists_unbounded_continuous_finite_improper_integral :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ ¬ BddAbove (f '' Ici 0) ∧
      (¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L)) ∧
      ∃ J : ℝ, Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 J) := by
  let a (n : ℕ) : ℝ≥0 := n
  let f := integrableSpikeTrain a
  obtain ⟨hc, hn, hi, hv⟩ := integrableSpikeTrain_spec a
  have hnat (n : ℕ) : f (n : ℝ) = n := by simpa [f, a] using (hv n).1
  refine ⟨f, hc, hn, ?_, ?_, _, intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn'⟩ := exists_nat_gt M
    have h := hM (show f (n : ℝ) ∈ f '' Ici 0 from ⟨n, Nat.cast_nonneg n, rfl⟩)
    rw [hnat] at h
    exact (not_le_of_gt hn') h
  · rintro ⟨L, hL⟩
    have H := hL.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) L
    simpa only [Function.comp_def, hnat] using H

end Real
