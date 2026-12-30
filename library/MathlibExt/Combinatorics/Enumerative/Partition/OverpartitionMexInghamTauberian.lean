/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMex
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.DerivedSet
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Ingham's Tauberian theorem

`MetaMathlibExt.ingham_tauberian` recovers coefficient asymptotics from radial growth
and bounds in complex cones. A Gaussian limit at the saddle point gives the mass
of short intervals after Fourier smoothing. Monotonicity then bounds the individual
coefficient by the masses immediately to its left and right.
-/

namespace MetaMathlibExt

open Asymptotics Filter Set Topology
open scoped ENNReal NNReal

private lemma ingham_differentiableOn {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q)) :
    DifferentiableOn ℂ (fun z => A (Complex.exp (-z))) {z : ℂ | 0 < z.re} := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    by_contra! h
    obtain ⟨r, hl, hu⟩ := exists_between h
    have hr' : r ≠ ⊤ := ne_top_of_lt hu
    lift r to ℝ≥0 using hr'
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hu
    have hs := (hseries (r : ℝ) (by simpa using hr1)).summable.norm
    have hh : (r : ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_summable
      simpa [norm_mul, norm_pow, p] using hs
    exact (not_lt_of_ge hh) hl
  have hP : HasFPowerSeriesOnBall A p 0 1 := by
    refine ⟨hr, by norm_num, ?_⟩
    intro q hq
    have hq' : ‖q‖ < 1 := by
      have he : Metric.eball (0 : ℂ) 1 = Metric.ball 0 1 := by
        simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1))
      simpa [he, Metric.mem_ball, dist_zero_right] using hq
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hseries q hq'
  intro z hz
  have hq : Complex.exp (-z) ∈ Metric.eball (0 : ℂ) 1 := by
    have he : Metric.eball (0 : ℂ) 1 = Metric.ball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1))
    rw [he, Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re]
    simpa using hz
  exact ((hP.analyticAt_of_mem hq).differentiableAt.comp z (by fun_prop)).differentiableWithinAt

private lemma ingham_radial_sum {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => a n * Real.exp (-t * n)) (A (Real.exp (-t))).re := by
  have hq : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_pos (-t)).le, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht
  have h := Complex.hasSum_re (hseries _ hq)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  simpa only [Real.exp_nat_mul, mul_comm (-t)] using h

private lemma ingham_radial_pos {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hradius : ∀ q : ℂ, 1 < ‖q‖ → ¬Summable (fun n => (a n : ℂ) * q ^ n))
    (hnonneg : ∀ n, 0 ≤ a n) {t : ℝ} (ht : 0 < t) :
    0 < (A (Real.exp (-t))).re := by
  have ha : ∃ n, 0 < a n := by
    by_contra! h
    have hz (n : ℕ) : a n = 0 := le_antisymm (h n) (hnonneg n)
    exact hradius 2 (by norm_num) (by simp [hz])
  obtain ⟨n, hn⟩ := ha
  have hs := ingham_radial_sum hseries ht
  rw [← hs.tsum_eq]
  exact (mul_pos hn (Real.exp_pos _)).trans_le
    (hs.summable.le_tsum n (fun k _ => mul_nonneg (hnonneg k) (Real.exp_pos _).le))

private lemma ingham_radial_limit {A : ℂ → ℂ} {α β C : ℝ}
    (hreal : IsEquivalent (𝓝[>] 0)
      (fun t : ℝ => A (Real.exp (-t)))
      (fun t : ℝ => ((α * t ^ β * Real.exp (C / t) : ℝ) : ℂ))) :
    Tendsto (fun t : ℝ => A (Real.exp (-t)) / (t ^ β * Real.exp (C / t) : ℝ))
      (𝓝[>] 0) (𝓝 (α : ℂ)) := by
  obtain ⟨u, hu, he⟩ := hreal.exists_eq_mul
  have h := hu.mul_const (α : ℂ)
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [he, self_mem_nhdsWithin] with t he ht
  have hβ := (Real.rpow_pos_of_pos (mem_Ioi.mp ht) β).ne'
  have hex := (Real.exp_pos (C / t)).ne'
  change A (Real.exp (-t)) = u t * (↑(α * t ^ β * Real.exp (C / t)) : ℂ) at he
  rw [he]
  push_cast
  field_simp [hβ, hex]

private lemma ingham_norm_le_radial {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hnonneg : ∀ n, 0 ≤ a n) {z : ℂ} (hz : 0 < z.re) :
    ‖A (Complex.exp (-z))‖ ≤ ‖A (Real.exp (-z.re))‖ := by
  have hq : ‖Complex.exp (-z)‖ < 1 := by simpa [Complex.norm_exp] using hz
  have hs := ingham_radial_sum hseries hz
  have hn (n : ℕ) : ‖(a n : ℂ) * Complex.exp (-z) ^ n‖ = a n * Real.exp (-z.re * n) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hnonneg n),
      Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul, mul_comm (n : ℝ)]
  rw [← (hseries _ hq).tsum_eq]
  have hh : Summable (fun n => ‖(a n : ℂ) * Complex.exp (-z) ^ n‖) := by
    simpa only [hn] using hs.summable
  exact (norm_tsum_le_tsum_norm hh).trans (by
    simpa only [hn, hs.tsum_eq] using Complex.re_le_norm (A (Real.exp (-z.re))))

private noncomputable def inghamSaddle (A : ℂ → ℂ) (β C s : ℝ) (w : ℂ) : ℂ :=
  A (Complex.exp (-((s ^ 2 : ℝ) * (1 + (s : ℂ) * w)))) /
    ((s ^ 2) ^ β : ℝ) * Complex.exp ((C : ℂ) * w / s - (C / s ^ 2 : ℝ))

private lemma ingham_saddle_real {A : ℂ → ℂ} {β C s u : ℝ}
    (hs : 0 < s) (hu : 0 < 1 + s * u) :
    inghamSaddle A β C s u =
      (A (Real.exp (-(s ^ 2 * (1 + s * u)))) /
        ((s ^ 2 * (1 + s * u)) ^ β * Real.exp (C / (s ^ 2 * (1 + s * u))) : ℝ)) *
      ((1 + s * u) ^ β * Real.exp (C * u ^ 2 / (1 + s * u)) : ℝ) := by
  have he : C / (s ^ 2 * (1 + s * u)) + (C * u / s - C / s ^ 2) =
      C * u ^ 2 / (1 + s * u) := by
    field_simp [hs.ne', hu.ne']
    ring
  have harg : Complex.exp (-((↑(s ^ 2) : ℂ) * (1 + (s : ℂ) * (u : ℂ)))) =
      (Real.exp (-(s ^ 2 * (1 + s * u))) : ℂ) := by push_cast; rfl
  have hc : (C : ℂ) * (u : ℂ) / (s : ℂ) - (↑(C / s ^ 2) : ℂ) =
      (↑(C * u / s - C / s ^ 2) : ℂ) := by push_cast; rfl
  unfold inghamSaddle
  rw [harg, hc, ← Complex.ofReal_exp, ← he, Real.exp_add, Real.mul_rpow (sq_nonneg s) hu.le]
  push_cast
  field_simp [(Real.rpow_pos_of_pos hu β).ne', (Real.exp_pos _).ne',
    (Real.rpow_pos_of_pos (sq_pos_of_pos hs) β).ne']

private lemma ingham_saddle_norm {a : ℕ → ℝ} {A : ℂ → ℂ} {β C s : ℝ} {w : ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hnonneg : ∀ n, 0 ≤ a n) (hs : 0 < s) (hw : 0 < 1 + s * w.re) :
    ‖inghamSaddle A β C s w‖ ≤ ‖inghamSaddle A β C s w.re‖ := by
  have hz : (((s ^ 2 : ℝ) : ℂ) * (1 + (s : ℂ) * w)).re = s ^ 2 * (1 + s * w.re) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have h := ingham_norm_le_radial hseries hnonneg (z := (s ^ 2 : ℝ) * (1 + (s : ℂ) * w))
    (by rw [hz]; positivity)
  unfold inghamSaddle
  simp only [norm_mul, norm_div, Complex.norm_exp]
  rw [hz] at h
  have hreal : Complex.exp (-((↑(s ^ 2) : ℂ) * (1 + (s : ℂ) * w.re))) =
      (Real.exp (-(s ^ 2 * (1 + s * w.re))) : ℂ) := by push_cast; rfl
  rw [hreal]
  have hre (v : ℂ) : ((C : ℂ) * v / (s : ℂ) - (C / s ^ 2 : ℝ)).re =
      C * v.re / s - C / s ^ 2 := by
    simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  simp only [hre, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (norm_nonneg _))
    (Real.exp_pos _).le

private lemma ingham_saddle_real_tendsto {A : ℂ → ℂ} {α β C : ℝ} {s : ℕ → ℝ}
    (hr : Tendsto (fun t : ℝ => A (Real.exp (-t)) / (t ^ β * Real.exp (C / t) : ℝ))
      (𝓝[>] 0) (𝓝 (α : ℂ)))
    (hs : Tendsto s atTop (𝓝 0)) (hsp : ∀ᶠ n in atTop, 0 < s n) (u : ℝ) :
    Tendsto (fun n => inghamSaddle A β C (s n) u) atTop
      (𝓝 ((α : ℂ) * Complex.exp ((C : ℂ) * (u : ℂ) ^ 2))) := by
  let v := fun n => 1 + s n * u
  have hv : Tendsto v atTop (𝓝 1) := by simpa [v] using (hs.mul_const u).const_add 1
  have hvp := hv.eventually (eventually_gt_nhds (zero_lt_one' ℝ))
  have ht : Tendsto (fun n => s n ^ 2 * v n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (hs.pow 2).mul hv, ?_⟩
    filter_upwards [hsp, hvp] with n hn hvn
    exact mul_pos (sq_pos_of_pos hn) hvn
  have hp := (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp hv
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.div hv one_ne_zero :
      Tendsto (fun n => C * u ^ 2 / v n) atTop (𝓝 (C * u ^ 2 / 1)))
  have h := (hr.comp ht).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hp.mul he))
  simp only [Real.one_rpow, div_one, one_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_pow] at h
  refine h.congr' ?_
  filter_upwards [hsp, hvp] with n hn hvn
  simpa [Function.comp_def, v, Complex.ofReal_exp] using
    (ingham_saddle_real (A := A) (β := β) (C := C) hn hvn).symm

private lemma ingham_saddle_tendsto {a : ℕ → ℝ} {A : ℂ → ℂ} {α β C : ℝ} {s : ℕ → ℝ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hnonneg : ∀ n, 0 ≤ a n) (hC : 0 < C)
    (hr : Tendsto (fun t : ℝ => A (Real.exp (-t)) / (t ^ β * Real.exp (C / t) : ℝ))
      (𝓝[>] 0) (𝓝 (α : ℂ)))
    (hs : Tendsto s atTop (𝓝 0)) (hsp : ∀ᶠ n in atTop, 0 < s n) (w : ℂ) :
    Tendsto (fun n => inghamSaddle A β C (s n) w) atTop
      (𝓝 ((α : ℂ) * Complex.exp ((C : ℂ) * w ^ 2))) := by
  let R := ‖w‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let U := Metric.ball (0 : ℂ) R
  have hw : w ∈ U := by simp [U, R, Metric.mem_ball, dist_zero_right]
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_ball _ _).isPreconnected
  let g := fun z : ℂ => (α : ℂ) * Complex.exp ((C : ℂ) * z ^ 2)
  have hrad := (continuous_norm.continuousAt.tendsto.comp hr).eventually
    (gt_mem_nhds (lt_add_one ‖(α : ℂ)‖))
  rw [eventually_nhdsWithin_iff] at hrad
  obtain ⟨δ, hδ, hrad⟩ := Metric.eventually_nhds_iff.mp hrad
  let d := min 1 (min (δ / 2) (1 / (2 * R)))
  have hd : 0 < d := by dsimp [d]; positivity
  let F (n : ℕ) : ℂ → ℂ := if 0 < s n ∧ s n < d then inghamSaddle A β C (s n)
    else fun _ => 0
  have hgood : ∀ᶠ n in atTop, 0 < s n ∧ s n < d := hsp.and (hs.eventually (gt_mem_nhds hd))
  have hfactor {t : ℝ} (ht : 0 < t ∧ t < d) {z : ℂ} (hz : z ∈ U) :
      1 / 2 < 1 + t * z.re ∧ 1 + t * z.re < 2 := by
    have hzr : ‖z‖ < R := by simpa [U, Metric.mem_ball] using hz
    have habs : |z.re| < R := Complex.abs_re_le_norm z |>.trans_lt hzr
    have htd : t < 1 / (2 * R) :=
      ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : t * |z.re| < 1 / 2 := by
      calc
        t * |z.re| < t * R := mul_lt_mul_of_pos_left habs ht.1
        _ = t * (2 * R) / 2 := by ring
        _ < 1 / 2 := by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * R)).mp htd]
    constructor <;> nlinarith [le_abs_self z.re, neg_abs_le z.re,
      mul_le_mul_of_nonneg_left (le_abs_self z.re) ht.1.le,
      mul_le_mul_of_nonneg_left (neg_abs_le z.re) ht.1.le]
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) U := by
    by_cases hn : 0 < s n ∧ s n < d
    · simp only [F, ite_eq_left hn]
      intro z hz
      let p : ℂ → ℂ := fun w => ((s n ^ 2 : ℝ) : ℂ) * (1 + (s n : ℂ) * w)
      have hm : p z ∈ {z : ℂ | 0 < z.re} := by
        change 0 < (p z).re
        simp only [p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.one_re]
        exact mul_pos (sq_pos_of_pos hn.1) (lt_trans (by norm_num) (hfactor hn hz).1)
      have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hA := ((ingham_differentiableOn hseries) (p z) hm).differentiableAt (hop.mem_nhds hm)
      have hcomp := hA.comp z (f := p) (by dsimp [p]; fun_prop)
      exact ((hcomp.div_const _).mul (by fun_prop)).differentiableWithinAt
    · simp only [F, ite_eq_right hn]
      exact differentiableOn_const _
  let M := max ((1 / 2 : ℝ) ^ β) ((2 : ℝ) ^ β)
  have hM : 0 ≤ M := (Real.rpow_nonneg (by norm_num) β).trans (le_max_right _ _)
  have hB : ∀ n z, z ∈ U → ‖F n z‖ ≤ (‖(α : ℂ)‖ + 1) * (M * Real.exp (2 * C * R ^ 2)) := by
    intro n z hz
    by_cases hn : 0 < s n ∧ s n < d
    · let t := s n
      let u := z.re
      let v := 1 + t * u
      have hv : 1 / 2 < v ∧ v < 2 := hfactor hn hz
      have hvp : 0 < v := by linarith [hv.1]
      have ht1 : t < 1 := hn.2.trans_le (min_le_left _ _)
      have htδ : t < δ / 2 := hn.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hτ : 0 < t ^ 2 * v := mul_pos (sq_pos_of_pos hn.1) hvp
      have hτδ : t ^ 2 * v < δ := by
        calc
          t ^ 2 * v < t ^ 2 * 2 := mul_lt_mul_of_pos_left hv.2 (sq_pos_of_pos hn.1)
          _ ≤ 2 * t := by nlinarith [mul_le_mul_of_nonneg_left ht1.le hn.1.le]
          _ < δ := by linarith
      have hdist : dist (t ^ 2 * v) 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ]
      have hratio := (hrad hdist (mem_Ioi.mpr hτ)).le
      have hpow : v ^ β ≤ M := by
        by_cases hβ : 0 ≤ β
        · exact (Real.rpow_le_rpow hvp.le hv.2.le hβ).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hv.1.le (le_of_not_ge hβ)).trans
            (le_max_left _ _)
      have habs : |u| ≤ R := (Complex.abs_re_le_norm z).trans
        (by simpa [U, Metric.mem_ball] using (Metric.mem_ball.mp hz).le)
      have hexp : Real.exp (C * u ^ 2 / v) ≤ Real.exp (2 * C * R ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hvp]
        have husq : u ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp habs]
        calc
          C * u ^ 2 ≤ C * R ^ 2 := mul_le_mul_of_nonneg_left husq hC.le
          _ = (2 * C * R ^ 2) * (1 / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hv.1.le (by positivity)
      simp only [F, ite_eq_left hn]
      refine (ingham_saddle_norm hseries hnonneg hn.1 hvp).trans ?_
      rw [ingham_saddle_real hn.1 hvp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul hratio (mul_le_mul hpow hexp (by positivity) hM)
        (by positivity) (by positivity)
    · simp only [F, ite_eq_right hn, norm_zero]
      positivity
  have hLB :=
    MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le hU
      (by positivity : 0 ≤ (‖(α : ℂ)‖ + 1) * (M * Real.exp (2 * C * R ^ 2))) hB
  let S := Complex.ofReal '' Ioo (-R) R
  have hS : S ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [U, Metric.mem_ball, abs_lt] using hu
  have haccR : AccPt (0 : ℝ) (𝓟 (Ioo (-R) R)) := by
    rw [accPt_principal_iff_nhdsWithin]
    have hmem : Ioo (-R) R ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hR) hR
    have hle : 𝓝[≠] (0 : ℝ) ≤ 𝓝[Ioo (-R) R] 0 :=
      nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds hmem)
    rw [Set.sdiff_eq, nhdsWithin_inter, inf_eq_right.mpr hle]
    infer_instance
  have hacc : AccPt (0 : ℂ) (𝓟 S) := by
    simpa [S, Filter.map_principal] using AccPt.map haccR Complex.continuous_ofReal.continuousAt
      Complex.ofReal_injective
  have hg (z : ℂ) (hz : z ∈ S) : Tendsto (fun n => F n z) atTop (𝓝 (g z)) := by
    obtain ⟨u, -, rfl⟩ := hz
    apply (ingham_saddle_real_tendsto hr hs hsp u).congr'
    filter_upwards [hgood] with n hn
    simp [F, hn]
  obtain ⟨f, hf, hfS, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.vitali hU hUc F hF
    hLB hS ⟨0, Metric.mem_ball_self hR, hacc⟩ g hg
  have heq : EqOn f g U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd hU)
      (Differentiable.differentiableOn (by dsimp [g]; fun_prop) |>.analyticOnNhd hU) hUc
      (Metric.mem_ball_self hR)
    exact (accPt_iff_frequently_nhdsNE.mp hacc).mono hfS
  change Tendsto _ atTop (𝓝 (g w))
  rw [← heq hw]
  apply (hlim.tendsto_at hw).congr'
  filter_upwards [hgood] with n hn
  simp [F, hn]

open MeasureTheory Complex
open scoped FourierTransform Convolution

private lemma ingham_cone_gaussian {A : ℂ → ℂ} {β C : ℝ} {s : ℕ → ℝ}
    (hC : 0 < C) (hs : Tendsto s atTop (𝓝 0)) (hsp : ∀ᶠ n in atTop, 0 < s n)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hcomplex : IsBigO (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z => A (Complex.exp (-z)))
      (fun z => ((‖z‖ ^ β * Real.exp (C / ‖z‖) : ℝ) : ℂ))) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ u : ℝ, |s n * u| ≤ Δ →
      ‖inghamSaddle A β C (s n) ((u : ℂ) * I)‖ ≤ K * Real.exp (-b * u ^ 2) := by
  obtain ⟨k, hk, hbound⟩ := hcomplex.exists_pos
  rw [isBigOWith_iff, eventually_nhdsWithin_iff] at hbound
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp hbound
  let B := 1 + Δ
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨k * B ^ max β 0, C / (B * (B + 1)), by positivity, by positivity, ?_⟩
  have hsmall : ∀ᶠ n in atTop, s n ^ 2 * B < ε := by
    have hh : Tendsto (fun n => s n ^ 2 * B) atTop (𝓝 0) := by
      simpa using (hs.pow 2).mul_const B
    exact hh.eventually (gt_mem_nhds hε)
  filter_upwards [hsp, hsmall] with n hn hsmalln u hu
  let t := s n
  let v := (1 : ℂ) + (t * u : ℝ) * I
  let z := (t ^ 2 : ℝ) * v
  let r := ‖v‖
  have hvre : v.re = 1 := by simp [v, mul_re, add_re]
  have hvim : v.im = t * u := by simp [v, mul_im, add_im]
  have hzre : z.re = t ^ 2 := by
    simp only [z, mul_re, ofReal_re, ofReal_im, hvre, mul_one, zero_mul, sub_zero]
  have hzim : z.im = t ^ 2 * (t * u) := by
    simp only [z, mul_im, ofReal_re, ofReal_im, hvim, zero_mul, add_zero]
  have hzabs : ‖z‖ = t ^ 2 * r := by simp [z, r]
  have hr₁ : 1 ≤ r := by simpa only [hvre] using re_le_norm v
  have hrp : 0 < r := zero_lt_one.trans_le hr₁
  have hrB : r ≤ B := (norm_add_le _ _).trans (by simpa [B, norm_mul, v] using hu)
  have hrsq : r ^ 2 = 1 + (t * u) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hvre, hvim]
    ring
  have hzmem : 0 < z.re ∧ |z.im| ≤ Δ * z.re := by
    rw [hzre, hzim, abs_mul, abs_of_nonneg (sq_nonneg t), mul_comm Δ]
    exact ⟨sq_pos_of_pos hn, mul_le_mul_of_nonneg_left hu (sq_nonneg t)⟩
  have hA := hbound (y := z) (by
    rw [dist_zero_right, hzabs]
    exact (mul_le_mul_of_nonneg_left hrB (sq_nonneg t)).trans_lt hsmalln) hzmem
  have heq : C / (t ^ 2 * r) - C / t ^ 2 = - (C / (r * (r + 1))) * u ^ 2 := by
    have hf : (r - 1) * (r + 1) = t ^ 2 * u ^ 2 := by nlinarith [hrsq]
    have ht_ne : t ≠ 0 := hn.ne'
    have hr1_ne : r + 1 ≠ 0 := (by positivity : 0 < r + 1).ne'
    field_simp [ht_ne, hrp.ne', hr1_ne]
    linear_combination -hf
  have he : C / (t ^ 2 * r) - C / t ^ 2 ≤ - (C / (B * (B + 1))) * u ^ 2 := by
    rw [heq]
    have hden : r * (r + 1) ≤ B * (B + 1) :=
      mul_le_mul hrB (add_le_add_left hrB 1) (by positivity) (by positivity)
    have hb := div_le_div_of_nonneg_left hC.le (by positivity : 0 < r * (r + 1)) hden
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]
  have hpow : r ^ β ≤ B ^ max β 0 :=
    (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_left _ _)).trans
      (Real.rpow_le_rpow hrp.le hrB (le_max_right _ _))
  have hz_eq : (↑(t ^ 2) : ℂ) * (1 + ↑t * ((u : ℂ) * I)) = z := by
    simp only [z, v, Complex.ofReal_mul, mul_assoc]
  have hre : ((C : ℂ) * ((u : ℂ) * I) / (t : ℂ) - (C / t ^ 2 : ℝ)).re =
      -(C / t ^ 2) := by
    rw [sub_re, div_ofReal_re]
    simp only [mul_re, ofReal_re, ofReal_im, I_re, mul_zero, zero_mul, sub_zero, zero_div,
      zero_sub]
  have hpositive : 0 ≤ ‖z‖ ^ β * Real.exp (C / ‖z‖) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) β) (Real.exp_pos _).le
  rw [norm_real, Real.norm_of_nonneg hpositive, hzabs] at hA
  change ‖inghamSaddle A β C t ((u : ℂ) * I)‖ ≤ _
  rw [inghamSaddle, hz_eq, norm_mul, norm_div, norm_exp, hre,
    norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg t) β)]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [Real.mul_rpow (sq_nonneg t) hrp.le]
  have hcancel : k * ((t ^ 2) ^ β * r ^ β * Real.exp (C / (t ^ 2 * r))) /
      (t ^ 2) ^ β * Real.exp (-(C / t ^ 2)) =
      k * (r ^ β * Real.exp (C / (t ^ 2 * r) - C / t ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have htpos : 0 < t := hn
    have hpos : (t ^ 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sq_pos_of_pos htpos) β).ne'
    field_simp [hpos]
  rw [hcancel, mul_assoc]
  gcongr

private noncomputable def inghamTriangle (u : ℝ) : ℝ := max (1 - |u|) 0

private noncomputable def inghamKernel (x : ℝ) : ℝ := Real.sinc (Real.pi * x) ^ 2

private lemma ingham_triangle_continuous : Continuous inghamTriangle :=
  (continuous_const.sub continuous_abs).max continuous_const

private lemma ingham_triangle_zero {u : ℝ} (h : 1 ≤ |u|) : inghamTriangle u = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private lemma ingham_kernel_integrable : Integrable inghamKernel := by
  have h : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have hx : Real.sinc x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one x)
    have hm : (x * Real.sinc x) ^ 2 ≤ 1 := by
      have he : x * Real.sinc x = Real.sin x := by
        by_cases hz : x = 0
        · simp [hz]
        · rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
      rw [he, sq_le_one_iff_abs_le_one]
      exact Real.abs_sin_le_one x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
    nlinarith [hm]
  exact h.comp_mul_left' Real.pi_ne_zero

private lemma ingham_fourier_triangle :
    𝓕 (fun u : ℝ => (inghamTriangle u : ℂ)) = fun x : ℝ => (inghamKernel x : ℂ) := by
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let f : ℝ → ℂ := J.indicator fun _ => 1
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (C := (1 : ℂ)) isCompact_Icc.measure_lt_top.ne)
  have hconv : (f ⋆[ContinuousLinearMap.mul ℂ ℂ] f) = fun u => (inghamTriangle u : ℂ) := by
    funext u
    rw [convolution_def]
    let L := max (-(1 / 2 : ℝ)) (u - 1 / 2)
    let R := min (1 / 2 : ℝ) (u + 1 / 2)
    have hfun : (fun t => f t * f (u - t)) = (Icc L R).indicator (fun _ => (1 : ℂ)) := by
      funext t
      have he : t ∈ J ∧ u - t ∈ J ↔ t ∈ Icc L R := by
        simp only [J, L, R, mem_Icc, max_le_iff, le_min_iff]
        constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      simp only [f, indicator_apply]
      split_ifs <;> simp_all
    simp only [ContinuousLinearMap.mul_apply', hfun, integral_indicator measurableSet_Icc,
      integral_const, measureReal_def, Complex.real_smul, mul_one]
    congr 1
    by_cases hu : 0 ≤ u
    · simp [L, R, inghamTriangle, abs_of_nonneg hu, ENNReal.toReal_ofReal',
        max_eq_right (by linarith : -(1 / 2 : ℝ) ≤ u - 1 / 2),
        min_eq_left (by linarith : (1 / 2 : ℝ) ≤ u + 1 / 2)]
      congr 1
      ring
    · simp [L, R, inghamTriangle, abs_of_neg (lt_of_not_ge hu), ENNReal.toReal_ofReal',
        max_eq_left (by linarith : u - 1 / 2 ≤ -(1 / 2 : ℝ)),
        min_eq_right (by linarith : u + 1 / 2 ≤ (1 / 2 : ℝ))]
      congr 1
      ring
  have hfF (x : ℝ) : 𝓕 f x = (Real.sinc (Real.pi * x) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let c := -2 * Real.pi * x
    have hfun : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * x) * I) • f v) =
        J.indicator (fun v => Complex.exp (↑(c * v) * I)) := by
      funext v
      by_cases hv : v ∈ J
      · simp [f, hv, c, mul_right_comm]
      · simp [f, hv]
    rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    by_cases hx : x = 0
    · subst x
      norm_num [c]
    · have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (by positivity) hx
      rw [intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => Complex.exp ((t : ℂ) * I)) hc]
      have h₁ : c * -(1 / 2) = -(c / 2) := by ring
      have h₂ : c * (1 / 2) = c / 2 := by ring
      have h₃ : c / 2 = -(Real.pi * x) := by dsimp [c]; ring
      rw [h₁, h₂, integral_exp_mul_I_eq_sinc, Complex.real_smul]
      have hscalar : c⁻¹ * (2 * (c / 2) * Real.sinc (c / 2)) = Real.sinc (c / 2) := by
        field_simp [hc]
      exact_mod_cast hscalar.trans (by rw [h₃, Real.sinc_neg])
  funext x
  rw [← hconv, Real.fourier_mul_convolution_eq hf hf, hfF, inghamKernel,
    Complex.ofReal_pow, pow_two]

private lemma ingham_triangle_integrable : Integrable (fun u : ℝ => (inghamTriangle u : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport (Complex.continuous_ofReal.comp
    ingham_triangle_continuous)
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro u hu
  by_contra hn
  have h : 1 ≤ |u| := le_of_not_gt fun hlt =>
    hn (mem_Icc.mpr ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩)
  exact hu (by simp [ingham_triangle_zero h])

private lemma ingham_kernel_fourierInv (u : ℝ) :
    (∫ x : ℝ, Complex.exp (↑(2 * Real.pi * x * u) * I) * (inghamKernel x : ℂ)) =
      (inghamTriangle u : ℂ) := by
  have hc : Continuous (fun u : ℝ => (inghamTriangle u : ℂ)) :=
    Complex.continuous_ofReal.comp ingham_triangle_continuous
  have h := hc.fourierInv_fourier_eq ingham_triangle_integrable
    (by rw [ingham_fourier_triangle]; exact ingham_kernel_integrable.ofReal)
  rw [ingham_fourier_triangle] at h
  have he := congrFun h u
  rw [Real.fourierInv_eq'] at he
  simp only [RCLike.inner_apply, conj_trivial, mul_comm u, ← mul_assoc, smul_eq_mul] at he
  exact he

private noncomputable def inghamWeight (a : ℕ → ℝ) (β C s : ℝ) (k : ℕ) : ℝ :=
  a k * Real.exp (-s ^ 2 * k - C / s ^ 2) / ((s ^ 2) ^ β * s)

private noncomputable def inghamPoint (C s : ℝ) (k : ℕ) : ℝ := s ^ 2 * k - C / s ^ 2

private lemma ingham_weight_summable {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (β C : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable (inghamWeight a β C s) := by
  have h := (ingham_radial_sum hseries (sq_pos_of_pos hs)).summable
  change Summable (fun k : ℕ => a k * Real.exp (-s ^ 2 * k - C / s ^ 2) / ((s ^ 2) ^ β * s))
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  exact (h.mul_right (Real.exp (-(C / s ^ 2)))).div_const ((s ^ 2) ^ β * s)

private noncomputable def inghamPhase (z : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * z) * I)

private lemma ingham_phase_add (x y : ℝ) :
    inghamPhase x * inghamPhase y = inghamPhase (x + y) := by
  unfold inghamPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ingham_phase_norm (x : ℝ) : ‖inghamPhase x‖ = 1 := by
  simp [inghamPhase, Complex.norm_exp, Complex.mul_re]

private lemma ingham_series_fourier {a : ℕ → ℝ} {A : ℂ → ℂ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (β C : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasSum (fun k => (inghamWeight a β C s k : ℂ) * inghamPhase (-(y * inghamPoint C s k)))
      (inghamSaddle A β C s ((↑(2 * Real.pi * y / s) : ℂ) * I) / (s : ℂ)) := by
  let w : ℂ := (↑(2 * Real.pi * y / s) : ℂ) * I
  let z : ℂ := (↑(s ^ 2) : ℂ) * (1 + (s : ℂ) * w)
  let E : ℂ := Complex.exp ((C : ℂ) * w / s - (C / s ^ 2 : ℝ))
  have hz : z.re = s ^ 2 := by
    simp only [z, w, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.I_re, mul_zero, sub_zero, zero_mul,
      add_zero, mul_one]
  have hq : ‖Complex.exp (-z)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, hz, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (sq_pos_of_pos hs)
  have h := (((hseries _ hq).div_const (((s ^ 2) ^ β : ℝ) : ℂ)).mul_right E).div_const (s : ℂ)
  convert h using 1
  swap
  · rfl
  funext k
  change (inghamWeight a β C s k : ℂ) * inghamPhase (-(y * inghamPoint C s k)) =
    ((a k : ℂ) * Complex.exp (-z) ^ k / (↑((s ^ 2) ^ β) : ℂ) * E) / (s : ℂ)
  rw [← Complex.exp_nat_mul]
  unfold inghamWeight inghamPoint inghamPhase E
  push_cast
  rw [mul_comm (k : ℂ)]
  conv_lhs => rw [div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
  have he : -(s : ℂ) ^ 2 * k - (C : ℂ) / (s : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * -(↑y * ((s : ℂ) ^ 2 * k - (C : ℂ) / (s : ℂ) ^ 2)) * I =
      (-z) * (k : ℂ) + ((C : ℂ) * w / (s : ℂ) - (C : ℂ) / (s : ℂ) ^ 2) := by
    unfold z w
    push_cast
    field_simp [show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne']; ring
  rw [he, Complex.exp_add]
  ring

private lemma ingham_saddle_integral {a : ℕ → ℝ} {A : ℂ → ℂ} {α β C : ℝ} {s : ℕ → ℝ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hnonneg : ∀ n, 0 ≤ a n) (hC : 0 < C)
    (hr : Tendsto (fun t : ℝ => A (Real.exp (-t)) / (t ^ β * Real.exp (C / t) : ℝ))
      (𝓝[>] 0) (𝓝 (α : ℂ)))
    (hcomplex : ∀ Δ : ℝ, 0 < Δ → IsBigO
      (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z => A (Complex.exp (-z)))
      (fun z => ((‖z‖ ^ β * Real.exp (C / ‖z‖) : ℝ) : ℂ)))
    (hs : Tendsto s atTop (𝓝 0)) (hsp : ∀ᶠ n in atTop, 0 < s n) (ξ : ℝ) :
    Tendsto (fun n => ∫ u : ℝ, (inghamTriangle (s n * u + ξ) : ℂ) *
      inghamSaddle A β C (s n) (↑(2 * Real.pi * u) * I)) atTop
      (𝓝 ((inghamTriangle ξ * (α * Real.sqrt (Real.pi / (C * (2 * Real.pi) ^ 2))) : ℝ) : ℂ)) := by
  let d := 2 * Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  let Δ := d * (1 + |ξ|)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  obtain ⟨K, b, hK, hb, hbound⟩ := ingham_cone_gaussian hC hs hsp hΔ (hcomplex Δ hΔ)
  let G (n : ℕ) (u : ℝ) := (inghamTriangle (s n * u + ξ) : ℂ) *
    inghamSaddle A β C (s n) (↑(d * u) * I)
  let g (u : ℝ) := (inghamTriangle ξ * (α * Real.exp (-(C * d ^ 2) * u ^ 2)) : ℝ)
  have hcont : ∀ᶠ n in atTop, Continuous (G n) := by
    filter_upwards [hsp] with n hn
    apply Continuous.mul
      (Complex.continuous_ofReal.comp (ingham_triangle_continuous.comp (by fun_prop)))
    unfold inghamSaddle
    let z (u : ℝ) : ℂ := (↑(s n ^ 2) : ℂ) * (1 + (s n : ℂ) * (↑(d * u) * I))
    have hmap : ∀ u, z u ∈ {z : ℂ | 0 < z.re} := by
      intro u
      change 0 < (z u).re
      simpa only [z, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.I_re, mul_zero, sub_zero, zero_mul, add_zero, mul_one] using
        sq_pos_of_pos hn
    have hz : Continuous z := by dsimp [z]; fun_prop
    have hA := (ingham_differentiableOn hseries).continuousOn.comp (f := z)
      (continuousOn_univ.mpr hz) (fun u _ => hmap u)
    apply Continuous.mul ((continuousOn_univ.mp hA).div_const _)
    fun_prop
  have hlim : Tendsto (fun n => ∫ u : ℝ, G n u) atTop (𝓝 (∫ u : ℝ, (g u : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => K * Real.exp (-(b * d ^ 2) * u ^ 2))
    · exact hcont.mono fun n hn => hn.aestronglyMeasurable
    · filter_upwards [hbound] with n hbn
      apply ae_of_all
      intro u
      have hgpos : 0 ≤ inghamTriangle (s n * u + ξ) := le_max_right _ _
      have hgle : inghamTriangle (s n * u + ξ) ≤ 1 :=
        max_le (by linarith [abs_nonneg (s n * u + ξ)]) zero_le_one
      by_cases hz : 1 ≤ |s n * u + ξ|
      · simp [G, ingham_triangle_zero hz, mul_nonneg hK.le (Real.exp_pos _).le]
      have hentry : |s n * (d * u)| ≤ Δ := by
        rw [show s n * (d * u) = d * ((s n * u + ξ) - ξ) by ring, abs_mul, abs_of_pos hd]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hd.le
        linarith [lt_of_not_ge hz]
      change ‖(inghamTriangle (s n * u + ξ) : ℂ) * _‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgpos]
      refine (mul_le_of_le_one_left (norm_nonneg _) hgle).trans ?_
      convert hbn (d * u) hentry using 3; ring
    · exact (integrable_exp_neg_mul_sq (show 0 < b * d ^ 2 by positivity)).const_mul K
    · apply ae_of_all
      intro u
      have ht : Tendsto (fun n => s n * u + ξ) atTop (𝓝 ξ) := by
        simpa using (hs.mul_const u).add_const ξ
      have htri : ContinuousAt (fun x : ℝ => (inghamTriangle x : ℂ)) ξ :=
        (Complex.continuous_ofReal.comp ingham_triangle_continuous).continuousAt
      have h := (htri.tendsto.comp ht).mul
        (ingham_saddle_tendsto hseries hnonneg hC hr hs hsp (↑(d * u) * I))
      have he : (C : ℂ) * ((↑(d * u) : ℂ) * I) ^ 2 = (↑(-(C * d ^ 2) * u ^ 2) : ℂ) := by
        push_cast
        linear_combination (C : ℂ) * (d : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I_sq
      rw [he, ← Complex.ofReal_exp] at h
      simpa [G, g, Function.comp_def, Complex.ofReal_mul] using h
  have he : (∫ u : ℝ, (g u : ℂ)) =
      (↑(inghamTriangle ξ * (α * Real.sqrt (Real.pi / (C * d ^ 2)))) : ℂ) := by
    rw [integral_complex_ofReal]
    simp only [g, integral_const_mul, integral_gaussian]
  rw [he] at hlim
  exact hlim

private lemma ingham_kernel_continuous : Continuous inghamKernel := by
  unfold inghamKernel
  fun_prop

private lemma ingham_kernel_nonneg (x : ℝ) : 0 ≤ inghamKernel x := sq_nonneg _

private lemma ingham_kernel_le_one (x : ℝ) : inghamKernel x ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _)

private lemma ingham_kernel_zero : inghamKernel 0 = 1 := by simp [inghamKernel]

private lemma ingham_weighted_fourier {a : ℕ → ℝ} {A : ℂ → ℂ} {β C s : ℝ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hnonneg : ∀ n, 0 ≤ a n) (hs : 0 < s) (ξ : ℝ) :
    (∑' k, (↑(inghamWeight a β C s k * inghamKernel (inghamPoint C s k)) : ℂ) *
      inghamPhase (ξ * inghamPoint C s k)) =
    ∫ u : ℝ, (inghamTriangle (s * u + ξ) : ℂ) *
      inghamSaddle A β C s (↑(2 * Real.pi * u) * I) := by
  let w := inghamWeight a β C s
  let x := inghamPoint C s
  have hw (k : ℕ) : 0 ≤ w k := by unfold w inghamWeight; have := hnonneg k; positivity
  let P (v : ℝ) (k : ℕ) : ℂ :=
    (inghamTriangle v : ℂ) * ((w k : ℂ) * inghamPhase (-((v - ξ) * x k)))
  have hpNorm (v : ℝ) (k : ℕ) : ‖P v k‖ = inghamTriangle v * w k := by
    have h : 0 ≤ inghamTriangle v := le_max_right _ _
    simp only [P, norm_mul, ingham_phase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h, Real.norm_of_nonneg (hw k)]
  have htriR : Integrable inghamTriangle := ingham_triangle_integrable.re
  have hInt (k : ℕ) : Integrable (fun v => P v k) := by
    exact (htriR.mul_const (w k)).mono' (by
      apply Continuous.aestronglyMeasurable
      apply (Complex.continuous_ofReal.comp ingham_triangle_continuous).mul
      unfold inghamPhase
      fun_prop)
      (ae_of_all _ fun v => (hpNorm v k).le)
  have hIntNorm : Summable (fun k => ∫ v, ‖P v k‖) := by
    simp_rw [hpNorm, integral_mul_const]
    exact (ingham_weight_summable hseries β C hs).mul_left _
  have hIntegral := integral_tsum_of_summable_integral_norm hInt hIntNorm
  have hterm (k : ℕ) : (∫ v, P v k) =
      (↑(w k * inghamKernel (x k)) : ℂ) * inghamPhase (ξ * x k) := by
    have he (v : ℝ) : P v k = (w k * inghamPhase (ξ * x k)) *
        (inghamPhase (-(v * x k)) * (inghamTriangle v : ℂ)) := by
      unfold P
      rw [show -((v - ξ) * x k) = ξ * x k + -(v * x k) by ring, ← ingham_phase_add]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    have hi := congrFun ingham_fourier_triangle (x k)
    rw [Real.fourier_real_eq_integral_exp_smul] at hi
    have hi' : (∫ v : ℝ, inghamPhase (-(v * x k)) * (inghamTriangle v : ℂ)) =
        (inghamKernel (x k) : ℂ) := by
      rw [← hi]
      apply integral_congr_ae
      apply ae_of_all
      intro v
      have hv : 2 * Real.pi * -(v * x k) = -2 * Real.pi * v * x k := by ring
      simp only [inghamPhase, smul_eq_mul, hv]
    rw [hi', Complex.ofReal_mul]
    ring
  have hfunc (v : ℝ) : (∑' k, P v k) =
      (inghamTriangle v : ℂ) *
        (inghamSaddle A β C s (↑(2 * Real.pi * (v - ξ) / s) * I) / (s : ℂ)) := by
    exact ((ingham_series_fourier hseries β C hs (v - ξ)).mul_left _).tsum_eq
  simp_rw [hterm, hfunc] at hIntegral
  change _ = _
  rw [hIntegral]
  let g (v : ℝ) : ℂ :=
    (inghamTriangle v : ℂ) *
      (inghamSaddle A β C s (↑(2 * Real.pi * (v - ξ) / s) * I) / (s : ℂ))
  change (∫ v, g v) = _
  have htrans : ∫ u : ℝ, g (u + ξ) = ∫ v, g v := by
    exact (measurePreserving_add_right (volume : Measure ℝ) ξ).integral_comp
      (MeasurableEquiv.addRight ξ).measurableEmbedding _
  have hscale := Measure.integral_comp_mul_left (fun u => g (u + ξ)) s
  rw [htrans, abs_of_pos (inv_pos.mpr hs)] at hscale
  have he (u : ℝ) : g (s * u + ξ) =
      ((s : ℂ)⁻¹) * ((inghamTriangle (s * u + ξ) : ℂ) *
        inghamSaddle A β C s (↑(2 * Real.pi * u) * I)) := by
    unfold g
    rw [add_sub_cancel_right, show 2 * Real.pi * (s * u) / s = 2 * Real.pi * u by
      field_simp [hs.ne'], div_eq_mul_inv]
    ring
  simp_rw [he] at hscale
  rw [integral_const_mul, Complex.real_smul, Complex.ofReal_inv] at hscale
  exact (mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast hs.ne')) hscale).symm

private lemma ingham_weighted_interval {w x : ℕ → ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : ∀ n k, 0 ≤ w n k) (hs : ∀ n, Summable (w n))
    (hfourier : ∀ ξ : ℝ, Tendsto (fun n => ∑' k, (w n k : ℂ) * inghamPhase (ξ * x n k))
      atTop (𝓝 ((inghamTriangle ξ * D : ℝ) : ℂ))) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun n => ∑' k, (Icc l r).indicator (fun _ => w n k) (x n k)) atTop
      (𝓝 (D * ∫ y in Icc l r, inghamKernel y)) := by
  let ρ : ℝ → ℝ≥0 := fun y => Real.toNNReal (inghamKernel y)
  have hρ : ∀ y, (ρ y : ℝ) = inghamKernel y :=
    fun y => Real.coe_toNNReal _ (ingham_kernel_nonneg y)
  have hmρ : Measurable ρ := ingham_kernel_continuous.measurable.real_toNNReal
  let ν₀ := (volume : Measure ℝ).withDensity (fun y => ↑(ρ y))
  have hν_apply (E : Set ℝ) (hE : MeasurableSet E) :
      ν₀ E = ENNReal.ofReal (∫ y in E, inghamKernel y) := by
    rw [withDensity_apply _ hE, ofReal_integral_eq_lintegral_ofReal
      ingham_kernel_integrable.integrableOn (ae_of_all _ ingham_kernel_nonneg)]
    rfl
  have hνmass : ν₀ univ = 1 := by
    have h : (∫ y : ℝ, inghamKernel y) = 1 := by
      simpa [inghamTriangle, integral_complex_ofReal] using ingham_kernel_fourierInv 0
    rw [hν_apply _ MeasurableSet.univ, Measure.restrict_univ, h, ENNReal.ofReal_one]
  let ν : ProbabilityMeasure ℝ := ⟨ν₀, ⟨hνmass⟩⟩
  have hνFourier (ξ : ℝ) : charFun ν (2 * Real.pi * ξ) = (inghamTriangle ξ : ℂ) := by
    rw [charFun_apply_real]
    change (∫ y : ℝ, Complex.exp (↑(2 * Real.pi * ξ) * ↑y * I) ∂ν₀) = _
    rw [integral_withDensity_eq_integral_smul hmρ]
    rw [← ingham_kernel_fourierInv]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ρ y • Complex.exp _ = _
    rw [NNReal.smul_def, hρ y, Complex.real_smul]
    push_cast
    ring_nf
  let M (n : ℕ) := ∑' k, w n k
  have hM : Tendsto M atTop (𝓝 D) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hfourier 0)
    simpa [M, inghamPhase, inghamTriangle, ← Complex.ofReal_tsum, Function.comp_def] using h
  have hMp := hM.eventually (lt_mem_nhds hD)
  let μ₀ (n : ℕ) : Measure ℝ :=
    Measure.sum fun k => ENNReal.ofReal (w n k / M n) • Measure.dirac (x n k)
  have hμmass (n : ℕ) (hn : 0 < M n) : μ₀ n univ = 1 := by
    simp only [μ₀, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (hw n k) hn.le)
      ((hs n).div_const _), tsum_div_const, div_self hn.ne', ENNReal.ofReal_one]
  let μ (n : ℕ) : ProbabilityMeasure ℝ :=
    if hn : 0 < M n then ⟨μ₀ n, ⟨hμmass n hn⟩⟩ else ν
  have hμ_integ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (n : ℕ) (f : ℝ → E) (hn : 0 < M n) :
      (∫ y, f y ∂(μ n : Measure ℝ)) = (M n)⁻¹ • ∑' k, w n k • f (x n k) := by
    have he : μ n = (⟨μ₀ n, ⟨hμmass n hn⟩⟩ : ProbabilityMeasure ℝ) :=
      dite_eq_left hn
    rw [he, ProbabilityMeasure.coe_mk]
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (hw n _) hn.le), div_eq_inv_mul, mul_smul]
    exact tsum_const_smul'' _
  have hweak : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    obtain ⟨ξ, rfl⟩ : ∃ ξ : ℝ, t = 2 * Real.pi * ξ :=
      ⟨t / (2 * Real.pi), by field_simp [Real.pi_ne_zero]⟩
    rw [hνFourier]
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hM).inv₀
      (by exact_mod_cast hD.ne')).mul (hfourier ξ)
    have he : (↑D : ℂ)⁻¹ * (↑(inghamTriangle ξ * D) : ℂ) = (inghamTriangle ξ : ℂ) := by
      push_cast
      field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne']
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [hMp] with n hn
    rw [charFun_apply_real, hμ_integ n (fun y : ℝ => Complex.exp (↑(2 * Real.pi * ξ) * ↑y * I)) hn,
      Complex.real_smul, Complex.ofReal_inv]
    congr 1
    apply tsum_congr
    intro k
    simp only [inghamPhase, Complex.real_smul, Complex.ofReal_mul]
    ring_nf
  have hbd : (ν : Measure ℝ) (frontier (Icc l r)) = 0 := by
    change ν₀ _ = 0
    rw [frontier_Icc hlr]
    exact withDensity_absolutelyContinuous _ _
      (((Set.finite_singleton r).insert l).measure_zero volume)
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hbd
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Icc l r))).comp hprob
  have hlim := hM.mul hreal
  have hνr : (ν : Measure ℝ).real (Icc l r) = ∫ y in Icc l r, inghamKernel y := by
    change (ν₀ (Icc l r)).toReal = _
    rw [hν_apply _ measurableSet_Icc, ENNReal.toReal_ofReal (integral_nonneg ingham_kernel_nonneg)]
  change Tendsto (fun n => M n * (μ n : Measure ℝ).real (Icc l r)) atTop
    (𝓝 (D * (ν : Measure ℝ).real (Icc l r))) at hlim
  rw [hνr] at hlim
  refine hlim.congr' ?_
  filter_upwards [hMp] with n hn
  rw [← integral_indicator_one measurableSet_Icc, hμ_integ n ((Icc l r).indicator (1 : ℝ → ℝ)) hn,
    smul_eq_mul, mul_inv_cancel_left₀ hn.ne']
  apply tsum_congr
  intro k
  by_cases hk : x n k ∈ Icc l r <;> simp [hk]

private noncomputable def inghamLocalSum (a : ℕ → ℝ) (t F : ℝ) (m : ℕ) (l r : ℝ) :
    ℝ := ∑' k : ℕ, (Icc l r).indicator
      (fun x => t * (F * a k) * (Real.exp (-x) * inghamKernel x))
      (t * ((k : ℝ) - m))

-- Monotonicity bounds the coefficient at the center by the masses on either side.
private lemma ingham_lattice_bounds {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    {t F h c : ℝ} (ht : 0 < t) (hF : 0 ≤ F) (hh : 0 < h) (hc : 0 < c)
    (m : ℕ) (hn : ⌊h / t⌋₊ ≤ m)
    (hkernel : ∀ x ∈ Icc (-h) h, c ≤ Real.exp (-x) * inghamKernel x ∧
      Real.exp (-x) * inghamKernel x ≤ c⁻¹) :
    F * a m * (h * c) ≤ inghamLocalSum a t F m 0 h ∧
      inghamLocalSum a t F m (-h) 0 ≤ F * a m * ((h + t) * c⁻¹) := by
  classical
  let N := ⌊h / t⌋₊
  let x (k : ℕ) := t * ((k : ℝ) - m)
  have hN (k : ℕ) : t * (k : ℝ) ≤ h ↔ k ≤ N := by
    rw [mul_comm, ← le_div_iff₀ ht, Nat.le_floor_iff (div_nonneg hh.le ht.le)]
  have hplus (k : ℕ) : x k ∈ Icc 0 h ↔ k ∈ Finset.Icc m (m + N) := by
    have hle : 0 ≤ x k ↔ m ≤ k := by
      change 0 ≤ t * ((k : ℝ) - m) ↔ _
      rw [mul_nonneg_iff_of_pos_left ht, sub_nonneg, Nat.cast_le]
    rw [Set.mem_Icc, hle, Finset.mem_Icc]
    by_cases hk : m ≤ k
    · have he : x k = t * ((k - m : ℕ) : ℝ) := by simp only [x, Nat.cast_sub hk]
      rw [he, hN]
      omega
    · simp [hk]
  have hminus (k : ℕ) : x k ∈ Icc (-h) 0 ↔ k ∈ Finset.Icc (m - N) m := by
    have hle : x k ≤ 0 ↔ k ≤ m := by
      change t * ((k : ℝ) - m) ≤ 0 ↔ _
      rw [← mul_zero t, mul_le_mul_iff_right₀ ht, sub_nonpos, Nat.cast_le]
    rw [Set.mem_Icc, hle, Finset.mem_Icc]
    by_cases hk : k ≤ m
    · have he : -x k = t * ((m - k : ℕ) : ℝ) := by simp only [x, Nat.cast_sub hk]; ring
      rw [← neg_le_neg_iff, neg_neg, he, hN]
      omega
    · simp [hk]
  have hcardPlus : (Finset.Icc m (m + N)).card = N + 1 := by rw [Nat.card_Icc]; omega
  have hcardMinus : (Finset.Icc (m - N) m).card = N + 1 := by rw [Nat.card_Icc]; omega
  have hNt : t * (N : ℝ) ≤ h := (hN N).2 le_rfl
  have hN1 : h ≤ t * ((N : ℝ) + 1) := by
    have hlt := Nat.lt_floor_add_one (h / t)
    have he := (div_lt_iff₀ ht).mp hlt
    linarith
  have hmid : 0 ≤ F * a m := mul_nonneg hF (ha m)
  constructor
  · unfold inghamLocalSum
    rw [tsum_eq_sum (s := Finset.Icc m (m + N)) (fun k hk => indicator_of_notMem
      (mt (hplus k).1 hk) _)]
    calc
      F * a m * (h * c) ≤ ((N : ℝ) + 1) * (t * (F * a m) * c) := by
        have hm := mul_le_mul_of_nonneg_right hN1 (mul_nonneg hmid hc.le)
        linarith
      _ = ∑ _ ∈ Finset.Icc m (m + N), t * (F * a m) * c := by
        simp [hcardPlus, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have hx := (hplus k).2 hk
        rw [indicator_of_mem hx]
        have hmul := (hkernel _ ⟨by linarith [hx.1], hx.2⟩).1
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmono (Finset.mem_Icc.mp hk).1) hF) ht.le) hmul
          hc.le (mul_nonneg ht.le (mul_nonneg hF (ha k)))
  · unfold inghamLocalSum
    rw [tsum_eq_sum (s := Finset.Icc (m - N) m) (fun k hk => indicator_of_notMem
      (mt (hminus k).1 hk) _)]
    calc
      _ ≤ ∑ _ ∈ Finset.Icc (m - N) m, t * (F * a m) * c⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        have hx := (hminus k).2 hk
        rw [indicator_of_mem hx]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmono (Finset.mem_Icc.mp hk).2) hF) ht.le)
          (hkernel _ ⟨hx.1, hx.2.trans hh.le⟩).2 (mul_nonneg (Real.exp_pos _).le
            (ingham_kernel_nonneg _)) (mul_nonneg ht.le hmid)
      _ = ((N : ℝ) + 1) * (t * (F * a m) * c⁻¹) := by
        simp [hcardMinus, nsmul_eq_mul]
      _ ≤ F * a m * ((h + t) * c⁻¹) := by
        have hm := mul_le_mul_of_nonneg_right (show t * ((N : ℝ) + 1) ≤ h + t by linarith)
          (mul_nonneg hmid (inv_nonneg.mpr hc.le))
        linarith

private lemma ingham_unsmooth {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    {t F : ℕ → ℝ} {m : ℕ → ℕ} {D : ℝ} (hD : 0 < D)
    (ht : ∀ n, 0 < t n) (hF : ∀ n, 0 ≤ F n) (ht₀ : Tendsto t atTop (𝓝 0))
    (htm : Tendsto (fun n => t n * (m n : ℝ)) atTop atTop)
    (hmass : ∀ l r : ℝ, l ≤ r → Tendsto
      (fun n => inghamLocalSum a (t n) (F n) (m n) l r) atTop
      (𝓝 (D * ∫ x in Icc l r, inghamKernel x))) :
    Tendsto (fun n => F n * a (m n)) atTop (𝓝 D) := by
  have hboth (l r : ℝ) (hl₀ : 0 ≤ l) (hl : l < D) (hr : D < r) :
      ∀ᶠ n in atTop, l < F n * a (m n) ∧ F n * a (m n) < r := by
    have hr₀ := hD.trans hr
    have hlD : l / D < 1 := (div_lt_iff₀ hD).mpr (by simpa using hl)
    have hroot : Real.sqrt (l / D) < 1 := by
      simpa using Real.sqrt_lt_sqrt (div_nonneg hl₀ hD.le) hlD
    have hDr : D / r < 1 := (div_lt_iff₀ hr₀).mpr (by simpa using hr)
    obtain ⟨c, hc, hc₁⟩ := exists_between (max_lt hroot hDr)
    have hc₀ : 0 < c := (Real.sqrt_nonneg _).trans_lt ((le_max_left _ _).trans_lt hc)
    have hcl : l < D * c ^ 2 := by
      have hsq := Real.sq_sqrt (div_nonneg hl₀ hD.le)
      have hlt := (sq_lt_sq₀ (Real.sqrt_nonneg _) hc₀.le).mpr ((le_max_left _ _).trans_lt hc)
      rw [hsq] at hlt
      linarith [(div_lt_iff₀ hD).mp hlt]
    have hcr : D < r * c := by
      simpa only [mul_comm c r] using (div_lt_iff₀ hr₀).mp ((le_max_right _ _).trans_lt hc)
    have hinv : 1 < c⁻¹ := by
      rw [one_lt_inv₀ hc₀]
      exact hc₁
    have hG : Continuous (fun x : ℝ => Real.exp (-x) * inghamKernel x) :=
      (Real.continuous_exp.comp continuous_neg).mul ingham_kernel_continuous
    have hG₀ : Real.exp (-(0 : ℝ)) * inghamKernel 0 = 1 := by simp [ingham_kernel_zero]
    have hh₁ := ingham_kernel_continuous.continuousAt.eventually
      (lt_mem_nhds (show c < inghamKernel 0 by rwa [ingham_kernel_zero]))
    have hh₂ := hG.continuousAt.eventually (Ioo_mem_nhds
      (show c < Real.exp (-(0 : ℝ)) * inghamKernel 0 by rwa [hG₀])
      (show Real.exp (-(0 : ℝ)) * inghamKernel 0 < c⁻¹ by rwa [hG₀]))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hh₁.and hh₂)
    let h := δ / 2
    have hh : 0 < h := by dsimp [h]; positivity
    have hclose (x : ℝ) (hx : x ∈ Icc (-h) h) :
        c ≤ inghamKernel x ∧ c ≤ Real.exp (-x) * inghamKernel x ∧
          Real.exp (-x) * inghamKernel x ≤ c⁻¹ := by
      have he : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hx).trans_lt (by dsimp [h]; linarith)
      obtain ⟨hk, hg₁, hg₂⟩ := hδ' he
      exact ⟨hk.le, hg₁.le, hg₂.le⟩
    have hIL : c * h ≤ ∫ x in Icc (-h) 0, inghamKernel x := by
      calc
        c * h = ∫ _ in Icc (-h) 0, c := by simp [integral_const, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal hh.le, mul_comm]
        _ ≤ _ := by
          apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
            ingham_kernel_integrable.integrableOn measurableSet_Icc
          intro x hx
          exact (hclose x ⟨hx.1, hx.2.trans hh.le⟩).1
    have hIR : (∫ x in Icc 0 h, inghamKernel x) ≤ h := by
      calc
        _ ≤ ∫ _ in Icc 0 h, (1 : ℝ) := by
          exact setIntegral_mono_on ingham_kernel_integrable.integrableOn
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
            (fun x _ => ingham_kernel_le_one x)
        _ = h := by simp [integral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal hh.le]
    have hleft := hmass (-h) 0 (by linarith)
    have hright := hmass 0 h hh.le
    have hgapL : l * ((h + 0) * c⁻¹) < D * ∫ x in Icc (-h) 0, inghamKernel x := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hIL hD.le)
      have h : l * h < (D * (c * h)) * c := by nlinarith [mul_lt_mul_of_pos_right hcl hh]
      simpa only [add_zero, div_eq_mul_inv, mul_assoc] using (div_lt_iff₀ hc₀).2 h
    have hgapR : D * (∫ x in Icc 0 h, inghamKernel x) < r * (h * c) := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hIR hD.le) ?_
      nlinarith [mul_lt_mul_of_pos_right hcr hh]
    have hLt := ((ht₀.const_add h).mul_const c⁻¹).const_mul l
    have hEL := hLt.eventually_lt hleft hgapL
    have hER := hright.eventually (gt_mem_nhds hgapR)
    filter_upwards [hEL, hER, htm.eventually (eventually_ge_atTop h)] with n hLn hRn htn
    have hn : ⌊h / t n⌋₊ ≤ m n := by
      refine Nat.cast_le (α := ℝ) |>.mp ?_
      exact (Nat.floor_le (div_nonneg hh.le (ht n).le)).trans
        ((div_le_iff₀ (ht n)).mpr (by simpa only [mul_comm] using htn))
    obtain ⟨hR, hL⟩ := ingham_lattice_bounds ha hmono (ht n) (hF n) hh hc₀
      (m n) hn (fun x hx => (hclose x hx).2)
    refine ⟨lt_of_mul_lt_mul_right (hLn.trans_le hL) ?_,
      lt_of_mul_lt_mul_right (hR.trans_lt hRn) (by positivity : 0 ≤ h * c)⟩
    exact mul_nonneg (add_nonneg hh.le (ht n).le) (inv_nonneg.mpr hc₀.le)
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases h : 0 ≤ l
    · exact (hboth l (D + 1) h hl (lt_add_one D)).mono fun _ hn => hn.1
    · exact Eventually.of_forall fun n => (lt_of_not_ge h).trans_le (mul_nonneg (hF n) (ha _))
  · intro r hr
    exact (hboth 0 r le_rfl hD hr).mono fun _ hn => hn.2

private lemma ingham_constant_pos {a : ℕ → ℝ} {A : ℂ → ℂ} {α β C : ℝ}
    (hseries : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (A q))
    (hradius : ∀ q : ℂ, 1 < ‖q‖ → ¬Summable (fun n => (a n : ℂ) * q ^ n))
    (hnonneg : ∀ n, 0 ≤ a n)
    (hreal : IsEquivalent (𝓝[>] 0)
      (fun t : ℝ => A (Real.exp (-t)))
      (fun t : ℝ => ((α * t ^ β * Real.exp (C / t) : ℝ) : ℂ))) : 0 < α := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (ingham_radial_limit hreal)
  have hα : 0 ≤ α := by
    apply ge_of_tendsto hr
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ (A (Real.exp (-t)) / ↑(t ^ β * Real.exp (C / t))).re
    rw [Complex.div_ofReal_re]
    exact div_nonneg (ingham_radial_pos hseries hradius hnonneg ht).le
      (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le β) (Real.exp_pos _).le)
  refine lt_of_le_of_ne hα ?_
  intro he
  subst α
  simp only [zero_mul, Complex.ofReal_zero] at hreal
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hz⟩ := (hpos.and (isEquivalent_zero_iff_eventually_zero.mp hreal)).exists
  have h := ingham_radial_pos hseries hradius hnonneg ht
  change A (Real.exp (-t)) = 0 at hz
  rw [hz, Complex.zero_re] at h
  exact (lt_irrefl (0 : ℝ)) h

private lemma ingham_normalization {α β C N : ℝ} (hC : 0 < C) (hN : 0 < N) :
    (α * Real.sqrt (Real.pi / (C * (2 * Real.pi) ^ 2))) *
        ((Real.sqrt (C / N)) ^ β * (Real.sqrt (Real.sqrt (C / N))) ^ 3) =
      α / (2 * Real.sqrt Real.pi) * C ^ ((2 * β + 1) / 4) * N ^ (-(2 * β + 3) / 4) := by
  let p : ℝ := (2 * β + 3) / 4
  have hdiv : 0 < C / N := div_pos hC hN
  have hpow : (Real.sqrt (C / N)) ^ β * (Real.sqrt (Real.sqrt (C / N))) ^ 3 =
      (C / N) ^ p := by
    have he : (Real.sqrt (Real.sqrt (C / N))) ^ 3 =
        (Real.sqrt (C / N)) ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_div_two_eq_sqrt _ (Real.sqrt_nonneg _)]
      norm_cast
    rw [he]
    rw [← Real.rpow_add (Real.sqrt_pos.2 hdiv), ← Real.rpow_div_two_eq_sqrt _ hdiv.le]
    congr 1
    dsimp [p]
    ring
  have hsqrt : Real.sqrt (Real.pi / (C * (2 * Real.pi) ^ 2)) =
      (2 * Real.sqrt Real.pi * Real.sqrt C)⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity)]
    have hp := Real.sq_sqrt Real.pi_pos.le
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', (Real.sqrt_pos.2 hC).ne', Real.pi_pos.ne']
    nlinarith
  rw [hpow, hsqrt, Real.div_rpow hC.le hN.le]
  have hCpow : (Real.sqrt C)⁻¹ * C ^ p = C ^ ((2 * β + 1) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hC.le, ← Real.rpow_add hC]
    congr 1
    dsimp [p]
    ring
  have hp : -p = -(2 * β + 3) / 4 := by dsimp [p]; ring
  calc
    _ = α / (2 * Real.sqrt Real.pi) *
        ((Real.sqrt C)⁻¹ * C ^ p) * (N ^ p)⁻¹ := by
      rw [mul_inv]
      ring
    _ = _ := by rw [hCpow, ← Real.rpow_neg hN.le, hp]

@[expose] public section

open QPochhammer

/--
**Ingham's Tauberian theorem.** Let $a : \mathbb{N} \to \mathbb{R}$ be nonnegative and weakly
increasing, let $A : \mathbb{C} \to \mathbb{C}$ be a function, and let $\alpha$, $\beta$, $C$
be real numbers with $C > 0$. Suppose that for every complex $q$ with $|q| < 1$ the series
$\sum_{n \ge 0} a(n) q^n$ is summable with sum $A(q)$, and that for every complex $q$ with
$|q| > 1$ it is not summable. Suppose also that $A(e^{-t}) \sim \alpha t^\beta e^{C/t}$ as
$t \to 0^+$ through positive reals, and that for every $\Delta > 0$,
$A(e^{-z}) = O(|z|^\beta e^{C/|z|})$ as $z \to 0$ within the cone
$\{z \in \mathbb{C} : \mathrm{Re}\, z > 0,\ |\mathrm{Im}\, z| \le \Delta\, \mathrm{Re}\, z\}$.
Then, as $n \to \infty$,
$$a(n) \sim \frac{\alpha}{2\sqrt{\pi}} C^{(2\beta + 1)/4} n^{-(2\beta + 3)/4} e^{2\sqrt{Cn}}.$$

Nothing is assumed about the series on the circle $|q| = 1$, since radius of convergence one
permits either behavior there.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Proposition 9.
-/
public theorem ingham_tauberian
    (a : ℕ → ℝ) (A : ℂ → ℂ) (α β C : ℝ)
    (hseries : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ => (a n : ℂ) * q ^ n) (A q))
    (hradius : ∀ q : ℂ, 1 < ‖q‖ →
      ¬Summable (fun n : ℕ => (a n : ℂ) * q ^ n))
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hmono : Monotone a)
    (hC : 0 < C)
    (hreal : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ => A (Real.exp (-t)))
      (fun t : ℝ => (α * t ^ β * Real.exp (C / t) : ℝ)))
    (hcomplex : ∀ Δ : ℝ, 0 < Δ →
      Asymptotics.IsBigO
        (nhdsWithin 0 {z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re})
        (fun z : ℂ => A (Complex.exp (-z)))
        (fun z : ℂ => ((‖z‖ ^ β * Real.exp (C / ‖z‖) : ℝ) : ℂ))) :
    Asymptotics.IsEquivalent atTop a
      (fun n : ℕ =>
        α / (2 * Real.sqrt Real.pi) * C ^ ((2 * β + 1) / 4) *
          (n : ℝ) ^ (-(2 * β + 3) / 4) *
          Real.exp (2 * Real.sqrt (C * n)))
    := by
  classical
  let m (n : ℕ) := n + 1
  let t (n : ℕ) := Real.sqrt (C / (m n : ℝ))
  let s (n : ℕ) := Real.sqrt (t n)
  have hm (n : ℕ) : 0 < (m n : ℝ) := by dsimp [m]; positivity
  have ht (n : ℕ) : 0 < t n := Real.sqrt_pos.2 (div_pos hC (hm n))
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (ht n)
  have hss (n : ℕ) : s n ^ 2 = t n := Real.sq_sqrt (ht n).le
  have htt (n : ℕ) : t n ^ 2 = C / m n := Real.sq_sqrt (div_pos hC (hm n)).le
  have hcenter (n : ℕ) : t n * (m n : ℝ) = C / t n := by
    apply (eq_div_iff (ht n).ne').2
    calc
      t n * (m n : ℝ) * t n = t n ^ 2 * m n := by ring
      _ = C := by rw [htt, div_mul_cancel₀ _ (hm n).ne']
  have hm₀ : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hm₀).const_mul C
    simpa only [t, Function.comp_def, ← div_eq_mul_inv, mul_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ht₀
  have hgrow : Tendsto (fun n => t n * (m n : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    have hp : 0 < C / max 1 K := by positivity
    filter_upwards [ht₀.eventually (gt_mem_nhds hp)] with n hn
    rw [hcenter]
    have hh := (lt_div_iff₀ (show 0 < max 1 K by positivity)).mp hn
    exact (le_max_right _ _).trans ((lt_div_iff₀ (ht n)).mpr (by linarith)).le
  let F (n : ℕ) : ℝ := Real.exp (-(2 * C / t n)) / ((t n) ^ β * s n ^ 3)
  have hF (n : ℕ) : 0 < F n := by dsimp [F]; positivity
  let D := α * Real.sqrt (Real.pi / (C * (2 * Real.pi) ^ 2))
  have hα := ingham_constant_pos hseries hradius hnonneg hreal
  have hD : 0 < D := by dsimp [D]; positivity
  let x (n k : ℕ) := inghamPoint C (s n) k
  let w (n k : ℕ) := inghamWeight a β C (s n) k * inghamKernel (x n k)
  have hw₀ (n k : ℕ) : 0 ≤ inghamWeight a β C (s n) k := by
    unfold inghamWeight
    have := hnonneg k
    positivity
  have hw (n k : ℕ) : 0 ≤ w n k := mul_nonneg (hw₀ n k) (ingham_kernel_nonneg _)
  have hw_sum (n : ℕ) : Summable (w n) := by
    refine (ingham_weight_summable hseries β C (hs n)).of_nonneg_of_le (hw n) ?_
    intro k
    exact mul_le_of_le_one_right (hw₀ n k) (ingham_kernel_le_one _)
  have hf (ξ : ℝ) : Tendsto (fun n => ∑' k, (w n k : ℂ) * inghamPhase (ξ * x n k))
      atTop (𝓝 ((inghamTriangle ξ * D : ℝ) : ℂ)) := by
    refine (ingham_saddle_integral hseries hnonneg hC (ingham_radial_limit hreal) hcomplex
      hs₀ (Eventually.of_forall hs) ξ).congr' ?_
    exact Eventually.of_forall fun n => (ingham_weighted_fourier hseries hnonneg (hs n) ξ).symm
  have hx (n k : ℕ) : x n k = t n * ((k : ℝ) - m n) := by
    change inghamPoint C (s n) k = _
    rw [inghamPoint, hss, mul_sub, hcenter]
  have hweight (n k : ℕ) :
      w n k = t n * (F n * a k) * (Real.exp (-(x n k)) * inghamKernel (x n k)) := by
    unfold w inghamWeight F
    rw [hss, hx, mul_sub, hcenter]
    rw [← mul_assoc (t n * _) _ (inghamKernel _)]
    congr 1
    have he : -(2 * C / t n) + -(t n * k - C / t n) = -t n * k - C / t n := by ring
    rw [← he, Real.exp_add]
    field_simp [(Real.rpow_pos_of_pos (ht n) β).ne', (hs n).ne']
    linear_combination a k * hss n
  have hmass (l r : ℝ) (hlr : l ≤ r) :
      Tendsto (fun n => inghamLocalSum a (t n) (F n) (m n) l r) atTop
        (𝓝 (D * ∫ y in Icc l r, inghamKernel y)) := by
    refine (ingham_weighted_interval hD hw hw_sum hf hlr).congr' (Eventually.of_forall fun n => ?_)
    unfold inghamLocalSum
    apply tsum_congr
    intro k
    rw [← hx]
    by_cases hk : x n k ∈ Icc l r <;> simp [hk, hweight]
  have hlim := ingham_unsmooth hnonneg hmono hD ht (fun n => (hF n).le) ht₀ hgrow hmass
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hlim.div_const D
  rw [div_self hD.ne'] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have he : C / t n = Real.sqrt (C * m n) := by
    apply (sq_eq_sq₀ (div_nonneg hC.le (ht n).le) (Real.sqrt_nonneg _)).mp
    rw [div_pow, htt, Real.sq_sqrt (mul_nonneg hC.le (hm n).le)]
    field_simp [hC.ne', (hm n).ne']
  have hnorm := ingham_normalization (α := α) (β := β) hC (hm n)
  change D * ((t n) ^ β * s n ^ 3) = _ at hnorm
  change _ = a (m n) / (_ * Real.exp (2 * Real.sqrt (C * m n)))
  rw [← hnorm]
  dsimp only [F]
  rw [show 2 * C / t n = 2 * (C / t n) by ring, he, Real.exp_neg]
  field_simp [(Real.rpow_pos_of_pos (ht n) β).ne', (hs n).ne', hD.ne',
    (Real.exp_pos _).ne']

end

end MetaMathlibExt
