/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Supremum and multiplication estimates for the interval Dirichlet Laplacian

For complex `f` with `f, f'` absolutely continuous on `[0, 1]`, `f(0) = f(1) = 0`, and
`f'' ∈ L²(0, 1)`:
- Integrating `Re f, Im f` against themselves on `[0, x]` and `[x, 1]` yields
  `‖f x‖² ≤ ∫₀¹ ‖f‖ ‖f'‖ ≤ ‖f‖₂ ‖f'‖₂`,
  hence `‖f‖₂ ≤ ‖f'‖₂`.
- Integrating `Re f, Im f` against `Re f', Im f'` on `[0, 1]` yields
  `‖f'‖₂² ≤ ∫₀¹ ‖f‖ ‖f''‖ ≤ ‖f‖₂ ‖f''‖₂`,
  hence `‖f'‖₂ ≤ ‖f''‖₂`.
- Combining gives
  `‖f x‖² ≤ ‖f‖₂ ‖f''‖₂ ≤ (ε / 2) ‖f''‖₂² + (1 / (2 ε)) ‖f‖₂²`
  for all `ε > 0`.
- For any `q ∈ L²(0, 1)`, `‖q f‖₂ ≤ (sup |f|) ‖q‖₂`, giving the zero relative
  operator bound.
-/

@[expose] public section

namespace WantedExt.Analysis.Calculus.DirichletSupNormWanted

open MeasureTheory Set

private theorem ac_comp_lipschitz_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private theorem ac_comp_lipschitz_im {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
  Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private theorem hasDerivAt_re_of {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => (f t).re) d.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im_of {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => (f t).im) d.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem memLp_of_continuousOn_Icc {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private theorem lpNorm_sq_eq_integral {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have h1 : lpNorm f 2 μ = (eLpNorm f 2 μ).toReal := rfl
  rw [h1, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hsq : ∀ t, ‖f t‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖f t‖ ^ 2) := fun t => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : Integrable (fun t => ‖f t‖ ^ 2) μ := by
    have hnorm := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hnorm
  calc (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ).toReal
      = (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ).toReal := by
          congr 1; exact lintegral_congr hsq
    _ = ∫ t, ‖f t‖ ^ 2 ∂μ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem integral_norm_mul_le_lpNorm_mul {f g : ℝ → ℂ} {μ : Measure ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ t, ‖f t‖ * ‖g t‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have hint : Integrable (fun t => ‖f t‖ * ‖g t‖) μ := hf.norm.integrable_mul hg.norm
  have hnn : 0 ≤ᵐ[μ] fun t => ‖f t‖ * ‖g t‖ :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hl : ENNReal.ofReal (∫ t, ‖f t‖ * ‖g t‖ ∂μ) ≤
      eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    have heq : (∫⁻ t, ENNReal.ofReal (‖f t‖ * ‖g t‖) ∂μ) =
        ∫⁻ t, ((fun x => ‖f x‖ₑ) * fun x => ‖g x‖ₑ) t ∂μ :=
      lintegral_congr fun t => by
        simp [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    rw [heq]
    simpa only [eLpNorm', ENNReal.toReal_ofNat] using hholder
  have hfin : eLpNorm f 2 μ * eLpNorm g 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne
  have hto := ENNReal.toReal_mono hfin hl
  rwa [ENNReal.toReal_ofReal
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.toReal_mul] at hto

private theorem abs_mul_add_abs_mul_le_norm_mul (z w : ℂ) :
    |z.re * w.re| + |z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (|z.re * w.re| + |z.im * w.im|) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [abs_mul]
    have h1 := sq_nonneg (|z.re| * |w.im| - |z.im| * |w.re|)
    nlinarith [sq_abs z.re, sq_abs z.im, sq_abs w.re, sq_abs w.im]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem sq_eval_le_integral_abs_mul_real {g g' : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt g (g' t) t)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hprod : Integrable (fun t => |g t * g' t|) (volume.restrict (Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    g x ^ 2 ≤ ∫ t in Ioo (0 : ℝ) 1, |g t * g' t| := by
  by_cases hx0 : x = 0
  · subst hx0; rw [hg0]; norm_num
    exact integral_nonneg fun t => by positivity
  by_cases hx1 : x = 1
  · subst hx1; rw [hg1]; norm_num
    exact integral_nonneg fun t => by positivity
  have hxoo : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have hderiv_Ioc : ∀ a b : ℝ, a ≤ b → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ t ∂volume, t ∈ uIoc a b → deriv g t = g' t := fun a b hab ha hb => by
    have hne : ∀ᵐ t : ℝ, t ≠ b := by
      rw [ae_iff]
      have : {t : ℝ | ¬t ≠ b} = {b} := by ext t; simp
      rw [this]; exact Real.volume_singleton
    have hIoo : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → deriv g t = g' t := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hderiv
      filter_upwards [hderiv] with t ht hmem
      exact (ht hmem).deriv
    filter_upwards [hIoo, hne] with t ht htb htmem
    rw [uIoc_of_le hab] at htmem
    exact ht ⟨lt_of_le_of_lt ha.1 htmem.1, lt_of_lt_of_le (lt_of_le_of_ne htmem.2 htb) hb.2⟩
  have hsub0x : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hsubx1 : uIcc x (1 : ℝ) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hx.1
  have hleft : g x ^ 2 = 2 * ∫ t in (0 : ℝ)..x, g t * g' t := by
    have hAC := hg.mono hsub0x
    have hIbp := hAC.integral_mul_deriv_eq_deriv_mul hAC
    rw [hg0, mul_zero, sub_zero, ← sq] at hIbp
    have h1 : ∫ t in (0 : ℝ)..x, g t * deriv g t = ∫ t in (0 : ℝ)..x, g t * g' t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv_Ioc 0 x hx.1 ⟨le_rfl, zero_le_one⟩ hx] with t ht hmem
      rw [ht hmem]
    have h2 : ∫ t in (0 : ℝ)..x, deriv g t * g t = ∫ t in (0 : ℝ)..x, g t * g' t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv_Ioc 0 x hx.1 ⟨le_rfl, zero_le_one⟩ hx] with t ht hmem
      rw [ht hmem, mul_comm]
    rw [h1, h2] at hIbp; linarith
  have hright : g x ^ 2 = -2 * ∫ t in x..1, g t * g' t := by
    have hAC := hg.mono hsubx1
    have hIbp := hAC.integral_mul_deriv_eq_deriv_mul hAC
    rw [hg1, mul_zero, zero_sub, ← sq] at hIbp
    have h1 : ∫ t in x..1, g t * deriv g t = ∫ t in x..1, g t * g' t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv_Ioc x 1 hx.2 hx ⟨zero_le_one, le_rfl⟩] with t ht hmem
      rw [ht hmem]
    have h2 : ∫ t in x..1, deriv g t * g t = ∫ t in x..1, g t * g' t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv_Ioc x 1 hx.2 hx ⟨zero_le_one, le_rfl⟩] with t ht hmem
      rw [ht hmem, mul_comm]
    rw [h1, h2] at hIbp; linarith
  have hbl : g x ^ 2 ≤ 2 * ∫ t in Ioc (0 : ℝ) x, |g t * g' t| := by
    rw [hleft, intervalIntegral.integral_of_le hx.1]
    have := abs_integral_le_integral_abs (f := fun t => g t * g' t)
      (μ := volume.restrict (Ioc (0 : ℝ) x))
    linarith [le_abs_self (∫ t in Ioc (0 : ℝ) x, g t * g' t)]
  have hbr : g x ^ 2 ≤ 2 * ∫ t in Ioc x (1 : ℝ), |g t * g' t| := by
    rw [hright, intervalIntegral.integral_of_le hx.2]
    have := abs_integral_le_integral_abs (f := fun t => g t * g' t)
      (μ := volume.restrict (Ioc x (1 : ℝ)))
    linarith [neg_le_abs (∫ t in Ioc x (1 : ℝ), g t * g' t)]
  have hprod_Ioc : Integrable (fun t => |g t * g' t|) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hsum : (∫ t in Ioc (0 : ℝ) x, |g t * g' t|) +
      (∫ t in Ioc x (1 : ℝ), |g t * g' t|) = ∫ t in Ioo (0 : ℝ) 1, |g t * g' t| := by
    have hu : Ioc (0 : ℝ) x ∪ Ioc x (1 : ℝ) = Ioc (0 : ℝ) 1 :=
      Ioc_union_Ioc_eq_Ioc hx.1 hx.2
    have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioc x (1 : ℝ)) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [← setIntegral_union hdisj measurableSet_Ioc
      (IntegrableOn.mono_set hprod_Ioc (Ioc_subset_Ioc_right hx.2))
      (IntegrableOn.mono_set hprod_Ioc (Ioc_subset_Ioc_left hx.1)),
      hu, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  linarith

private theorem ibp_sq_deriv_real {g g' g'' : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (hg' : AbsolutelyContinuousOnInterval g' 0 1)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫ t in Ioo (0 : ℝ) 1, g' t ^ 2 = -∫ t in Ioo (0 : ℝ) 1, g t * g'' t := by
  have hIbp := hg.integral_mul_deriv_eq_deriv_mul hg'
  rw [hg0, hg1, zero_mul, zero_mul, sub_zero, zero_sub] at hIbp
  have hne : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by
    rw [ae_iff]
    have : {t : ℝ | ¬t ≠ (1 : ℝ)} = {1} := by ext t; simp
    rw [this]; exact Real.volume_singleton
  have hda : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      deriv g t = g' t ∧ deriv g' t = g'' t := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hderiv
    filter_upwards [hderiv] with t ht hmem
    exact ⟨(ht hmem).1.deriv, (ht hmem).2.deriv⟩
  have hlhs : ∫ t in (0 : ℝ)..1, g t * deriv g' t = ∫ t in Ioo (0 : ℝ) 1, g t * g'' t := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
    filter_upwards [hda] with t ht hmem
    rw [(ht hmem).2]
  have hrhs : ∫ t in (0 : ℝ)..1, deriv g t * g' t = ∫ t in Ioo (0 : ℝ) 1, g' t ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
    filter_upwards [hda] with t ht hmem
    rw [(ht hmem).1, sq]
  rw [hlhs, hrhs] at hIbp
  linarith

/-- **Dirichlet sup norm and relative operator bound zero.** On complex $L^2(0,1)$ with Lebesgue
measure, let $Af=-f''$ on the $H^2$ functions with $f(0)=f(1)=0$. We use representatives $f,f'$
that are absolutely continuous on $[0,1]$, with successive derivatives $f',f''$ almost everywhere
on $(0,1)$ and $f''$ square integrable. There is no boundary condition on $f'$.

For every $\varepsilon>0$ and every $f$ in this domain,

$$\left(\sup_{x\in[0,1]} |f(x)|\right)^2 \le
\frac{\varepsilon}{2}\|f''\|_2^2 + \frac{1}{2\varepsilon}\|f\|_2^2.$$

For every $q\in L^2(0,1)$, the product $qf$ belongs to $L^2(0,1)$ throughout the domain of $A$.
For each $\delta>0$ there is a real $b$ depending only on $q$ and $\delta$ such that
$\|qf\|_2 \le \delta\|Af\|_2 + b\|f\|_2$ for all such $f$.

Note: this proof is derived here by integrating real and imaginary parts by parts on
`[0, x]`, `[x, 1]`, and `[0, 1]` to obtain
`‖f‖_∞² ≤ ‖f‖₂ ‖f'‖₂ ≤ ‖f‖₂ ‖f''‖₂`,
followed by the weighted AM–GM inequality and
Hölder's bound `‖q f‖₂ ≤ ‖f‖_∞ ‖q‖₂`.

Source: The ATLAS roadmap cites [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(2nd ed., AMS, 2014, §6.1, Problem 6.2, p. 160; (6.1), p. 157;
(2.120)–(2.122), pp. 95–96)][teschl2014mathematical] (not read; unverified). -/
theorem dirichlet_sup_norm_and_relative_bound_zero :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let dirichlet (f f' f'' : ℝ → ℂ) : Prop :=
      AbsolutelyContinuousOnInterval f 0 1 ∧ AbsolutelyContinuousOnInterval f' 0 1 ∧
      (∀ᵐ x ∂μ, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) ∧
      MemLp f'' 2 μ ∧ f 0 = 0 ∧ f 1 = 0
    (∀ ε : ℝ, 0 < ε → ∀ f f' f'', dirichlet f f' f'' →
      (sSup ((fun x ↦ ‖f x‖) '' Icc 0 1)) ^ 2 ≤
        ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2) ∧
    ∀ q : ℝ → ℂ, MemLp q 2 μ →
      (∀ f f' f'', dirichlet f f' f'' → MemLp (q * f) 2 μ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, ∀ f f' f'', dirichlet f f' f'' →
        lpNorm (q * f) 2 μ ≤ δ * lpNorm (-f'') 2 μ + b * lpNorm f 2 μ := by
  intro μ dirichlet
  have hpointwise : ∀ f f' f'', dirichlet f f' f'' →
      ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ^ 2 ≤ lpNorm f 2 μ * lpNorm f'' 2 μ := by
    intro f f' f'' ⟨hfAC, hf'AC, hderiv, hf''Lp, hf0, hf1⟩
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
      have h := hfAC.continuousOn
      rwa [uIcc_of_le zero_le_one] at h
    have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1) := by
      have h := hf'AC.continuousOn
      rwa [uIcc_of_le zero_le_one] at h
    have hfLp : MemLp f 2 μ := memLp_of_continuousOn_Icc hf_cont
    have hf'Lp : MemLp f' 2 μ := memLp_of_continuousOn_Icc hf'_cont
    have hreLp : MemLp (fun t => (f t).re) 2 μ := (memLp_re_im_iff.mpr hfLp).1
    have himLp : MemLp (fun t => (f t).im) 2 μ := (memLp_re_im_iff.mpr hfLp).2
    have hre'Lp : MemLp (fun t => (f' t).re) 2 μ := (memLp_re_im_iff.mpr hf'Lp).1
    have him'Lp : MemLp (fun t => (f' t).im) 2 μ := (memLp_re_im_iff.mpr hf'Lp).2
    have hre''Lp : MemLp (fun t => (f'' t).re) 2 μ := (memLp_re_im_iff.mpr hf''Lp).1
    have him''Lp : MemLp (fun t => (f'' t).im) 2 μ := (memLp_re_im_iff.mpr hf''Lp).2
    -- Step 1: ‖f x‖² ≤ ‖f‖₂ ‖f'‖₂ for all x ∈ [0, 1].
    have hsup1 : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖f x‖ ^ 2 ≤ lpNorm f 2 μ * lpNorm f' 2 μ := fun x hx => by
      have hre_le := sq_eval_le_integral_abs_mul_real (ac_comp_lipschitz_re hfAC)
        (hderiv.mono fun _ h => hasDerivAt_re_of h.1)
        (by simp [hf0]) (by simp [hf1]) (hreLp.integrable_mul hre'Lp).abs hx
      have him_le := sq_eval_le_integral_abs_mul_real (ac_comp_lipschitz_im hfAC)
        (hderiv.mono fun _ h => hasDerivAt_im_of h.1)
        (by simp [hf0]) (by simp [hf1]) (himLp.integrable_mul him'Lp).abs hx
      have hnorm_sq : ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      calc ‖f x‖ ^ 2
          = (f x).re ^ 2 + (f x).im ^ 2 := hnorm_sq
        _ ≤ (∫ t in Ioo (0 : ℝ) 1, |(f t).re * (f' t).re|) +
              (∫ t in Ioo (0 : ℝ) 1, |(f t).im * (f' t).im|) := add_le_add hre_le him_le
        _ = ∫ t, (|(f t).re * (f' t).re| + |(f t).im * (f' t).im|) ∂μ :=
              (integral_add (hreLp.integrable_mul hre'Lp).abs
                (himLp.integrable_mul him'Lp).abs).symm
        _ ≤ ∫ t, ‖f t‖ * ‖f' t‖ ∂μ :=
              integral_mono
                ((hreLp.integrable_mul hre'Lp).abs.add (himLp.integrable_mul him'Lp).abs)
                (hfLp.norm.integrable_mul hf'Lp.norm)
                fun t => abs_mul_add_abs_mul_le_norm_mul (f t) (f' t)
        _ ≤ lpNorm f 2 μ * lpNorm f' 2 μ := integral_norm_mul_le_lpNorm_mul hfLp hf'Lp
    -- Step 2: ‖f‖₂ ≤ ‖f'‖₂ by integrating Step 1 over (0, 1).
    have hpoincare1 : lpNorm f 2 μ ≤ lpNorm f' 2 μ := by
      have hsq_int : Integrable (fun t => ‖f t‖ ^ 2) μ := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          hfLp.integrable_norm_rpow (by norm_num) (by norm_num)
      have hconst_int : Integrable (fun _ : ℝ => lpNorm f 2 μ * lpNorm f' 2 μ) μ :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hle : lpNorm f 2 μ ^ 2 ≤ lpNorm f 2 μ * lpNorm f' 2 μ := by
        rw [lpNorm_sq_eq_integral hfLp]
        calc ∫ t, ‖f t‖ ^ 2 ∂μ
            ≤ ∫ _t, (lpNorm f 2 μ * lpNorm f' 2 μ) ∂μ := by
                refine integral_mono_ae hsq_int hconst_int ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                exact hsup1 t (Ioo_subset_Icc_self ht)
          _ = lpNorm f 2 μ * lpNorm f' 2 μ := by
                rw [setIntegral_const, Real.volume_real_Ioo]; norm_num
      have hnn : 0 ≤ lpNorm f 2 μ := ENNReal.toReal_nonneg
      have hnn' : 0 ≤ lpNorm f' 2 μ := ENNReal.toReal_nonneg
      nlinarith
    -- Step 3: ‖f'‖₂² ≤ ‖f‖₂ ‖f''‖₂ by integration by parts on [0, 1].
    have hgrad : lpNorm f' 2 μ ^ 2 ≤ lpNorm f 2 μ * lpNorm f'' 2 μ := by
      have hre_ibp := ibp_sq_deriv_real (ac_comp_lipschitz_re hfAC) (ac_comp_lipschitz_re hf'AC)
        (hderiv.mono fun _ h => ⟨hasDerivAt_re_of h.1, hasDerivAt_re_of h.2⟩)
        (by simp [hf0]) (by simp [hf1])
      have him_ibp := ibp_sq_deriv_real (ac_comp_lipschitz_im hfAC) (ac_comp_lipschitz_im hf'AC)
        (hderiv.mono fun _ h => ⟨hasDerivAt_im_of h.1, hasDerivAt_im_of h.2⟩)
        (by simp [hf0]) (by simp [hf1])
      have hre'_int : Integrable (fun t => (f' t).re ^ 2) μ :=
        (hre'Lp.integrable_mul hre'Lp).congr (Filter.Eventually.of_forall fun _ => by simp [sq])
      have him'_int : Integrable (fun t => (f' t).im ^ 2) μ :=
        (him'Lp.integrable_mul him'Lp).congr (Filter.Eventually.of_forall fun _ => by simp [sq])
      have hre_prod := hreLp.integrable_mul hre''Lp
      have him_prod := himLp.integrable_mul him''Lp
      have hsplit : lpNorm f' 2 μ ^ 2 =
          (∫ t in Ioo (0 : ℝ) 1, (f' t).re ^ 2) +
            (∫ t in Ioo (0 : ℝ) 1, (f' t).im ^ 2) := by
        rw [lpNorm_sq_eq_integral hf'Lp, ← integral_add hre'_int him'_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      calc lpNorm f' 2 μ ^ 2
          = (-∫ t, (f t).re * (f'' t).re ∂μ) + (-∫ t, (f t).im * (f'' t).im ∂μ) := by
              rw [hsplit, hre_ibp, him_ibp]
        _ ≤ (∫ t, |(f t).re * (f'' t).re| ∂μ) + (∫ t, |(f t).im * (f'' t).im| ∂μ) :=
              add_le_add
                ((neg_le_abs _).trans abs_integral_le_integral_abs)
                ((neg_le_abs _).trans abs_integral_le_integral_abs)
        _ = ∫ t, (|(f t).re * (f'' t).re| + |(f t).im * (f'' t).im|) ∂μ :=
              (integral_add hre_prod.abs him_prod.abs).symm
        _ ≤ ∫ t, ‖f t‖ * ‖f'' t‖ ∂μ :=
              integral_mono (hre_prod.abs.add him_prod.abs)
                (hfLp.norm.integrable_mul hf''Lp.norm)
                fun t => abs_mul_add_abs_mul_le_norm_mul (f t) (f'' t)
        _ ≤ lpNorm f 2 μ * lpNorm f'' 2 μ := integral_norm_mul_le_lpNorm_mul hfLp hf''Lp
    -- Step 4: ‖f'‖₂ ≤ ‖f''‖₂, then substitute into Step 1.
    have hpoincare2 : lpNorm f' 2 μ ≤ lpNorm f'' 2 μ := by
      have hnn' : 0 ≤ lpNorm f' 2 μ := ENNReal.toReal_nonneg
      have hnn'' : 0 ≤ lpNorm f'' 2 μ := ENNReal.toReal_nonneg
      have hmul : lpNorm f 2 μ * lpNorm f'' 2 μ ≤ lpNorm f' 2 μ * lpNorm f'' 2 μ :=
        mul_le_mul_of_nonneg_right hpoincare1 hnn''
      nlinarith
    intro x hx
    exact (hsup1 x hx).trans (mul_le_mul_of_nonneg_left hpoincare2 ENNReal.toReal_nonneg)
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∀ f f' f'', dirichlet f f' f'' →
      (sSup ((fun x ↦ ‖f x‖) '' Icc 0 1)) ^ 2 ≤
        ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2 := by
    intro ε hε f f' f'' hd
    set rhs := ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2
    have hrhs_nn : 0 ≤ rhs := by positivity
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ^ 2 ≤ rhs := fun x hx => by
      have h1 := hpointwise f f' f'' hd x hx
      have hsq := sq_nonneg (ε * lpNorm f'' 2 μ - lpNorm f 2 μ)
      have hamgm : lpNorm f 2 μ * lpNorm f'' 2 μ ≤ rhs := by
        dsimp only [rhs]
        have hpos : (0 : ℝ) < 2 * ε := by positivity
        have hdiff : 0 ≤ (ε * lpNorm f'' 2 μ - lpNorm f 2 μ) ^ 2 / (2 * ε) :=
          div_nonneg hsq hpos.le
        have hid : ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2 -
            lpNorm f 2 μ * lpNorm f'' 2 μ =
            (ε * lpNorm f'' 2 μ - lpNorm f 2 μ) ^ 2 / (2 * ε) := by
          field_simp; ring
        linarith
      exact h1.trans hamgm
    have hne : ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1).Nonempty :=
      ⟨‖f 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hle : sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) ≤ Real.sqrt rhs := by
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact Real.le_sqrt_of_sq_le (hpt x hx)
    have hnn : 0 ≤ sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) := by
      have hbdd : BddAbove ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) := by
        refine ⟨Real.sqrt rhs, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact Real.le_sqrt_of_sq_le (hpt x hx)
      exact (norm_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    calc (sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1)) ^ 2
        ≤ Real.sqrt rhs ^ 2 := pow_le_pow_left₀ hnn hle 2
      _ = rhs := Real.sq_sqrt hrhs_nn
  refine ⟨hpart1, fun q hq => ⟨?_, ?_⟩⟩
  · intro f f' f'' hd
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
      have h := hd.1.continuousOn
      rwa [uIcc_of_le zero_le_one] at h
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    refine MemLp.mono' (hq.norm.const_mul C)
      (hq.aestronglyMeasurable.mul
        ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.mul_apply, norm_mul]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  · intro δ hδ
    have hq_nn : 0 ≤ lpNorm q 2 μ := ENNReal.toReal_nonneg
    have hmul_le : ∀ f f' f'', dirichlet f f' f'' →
        lpNorm (q * f) 2 μ ≤ sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) * lpNorm q 2 μ := by
      intro f f' f'' hd
      have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
        have h := hd.1.continuousOn
        rwa [uIcc_of_le zero_le_one] at h
      have hbdd : BddAbove ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn hf_cont.norm).bddAbove
      set M := sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1)
      have hM_nn : 0 ≤ M :=
        (norm_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      have hqf_meas : AEStronglyMeasurable (q * f) μ :=
        hq.aestronglyMeasurable.mul
          ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      have hqf_ae : ∀ᵐ x ∂μ, ‖(q * f) x‖ ≤ ‖(M • q) x‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hM_nn]
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, Ioo_subset_Icc_self hx, rfl⟩)
          (norm_nonneg _)
      have he : eLpNorm (q * f) 2 μ ≤ eLpNorm (M • q) 2 μ :=
        eLpNorm_mono_ae hqf_meas hqf_ae
      have hconst : eLpNorm (M • q) 2 μ = ENNReal.ofReal M * eLpNorm q 2 μ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM_nn]
      rw [hconst] at he
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_lt_top.ne) he
      simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn] using hto
    by_cases hq0 : lpNorm q 2 μ = 0
    · refine ⟨0, fun f f' f'' hd => ?_⟩
      have hle := hmul_le f f' f'' hd
      rw [hq0, mul_zero] at hle
      have hnn : 0 ≤ δ * lpNorm (-f'') 2 μ := mul_nonneg hδ.le ENNReal.toReal_nonneg
      linarith
    · have hq_pos : 0 < lpNorm q 2 μ := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      set ε := 2 * (δ / lpNorm q 2 μ) ^ 2
      have hε_pos : 0 < ε := by positivity
      refine ⟨Real.sqrt (1 / (2 * ε)) * lpNorm q 2 μ, fun f f' f'' hd => ?_⟩
      have hM_sq := hpart1 ε hε_pos f f' f'' hd
      have hneg_eq : lpNorm (-f'') 2 μ = lpNorm f'' 2 μ := by
        simp only [lpNorm, eLpNorm_neg]
      have hf_nn : 0 ≤ lpNorm f 2 μ := ENNReal.toReal_nonneg
      have hf''_nn : 0 ≤ lpNorm f'' 2 μ := ENNReal.toReal_nonneg
      have hM_lin : sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) ≤
          Real.sqrt (ε / 2) * lpNorm f'' 2 μ + Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ := by
        have hrhs_nn : 0 ≤ Real.sqrt (ε / 2) * lpNorm f'' 2 μ +
            Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ := by positivity
        refine le_of_sq_le_sq ?_ hrhs_nn
        have hcross : 0 ≤ 2 * (Real.sqrt (ε / 2) * lpNorm f'' 2 μ) *
            (Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ) := by positivity
        have hexp : (Real.sqrt (ε / 2) * lpNorm f'' 2 μ +
            Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ) ^ 2 =
            ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2 +
              2 * (Real.sqrt (ε / 2) * lpNorm f'' 2 μ) *
                (Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ) := by
          have hs1 : Real.sqrt (ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
          have hs2 : Real.sqrt (1 / (2 * ε)) ^ 2 = 1 / (2 * ε) := Real.sq_sqrt (by positivity)
          nlinarith
        linarith
      have hcoeff : Real.sqrt (ε / 2) * lpNorm q 2 μ = δ := by
        have hhalf : ε / 2 = (δ / lpNorm q 2 μ) ^ 2 := by dsimp only [ε]; ring
        rw [hhalf, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hq_pos.ne']
      calc lpNorm (q * f) 2 μ
          ≤ sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) * lpNorm q 2 μ := hmul_le f f' f'' hd
        _ ≤ (Real.sqrt (ε / 2) * lpNorm f'' 2 μ +
              Real.sqrt (1 / (2 * ε)) * lpNorm f 2 μ) * lpNorm q 2 μ :=
              mul_le_mul_of_nonneg_right hM_lin hq_nn
        _ = (Real.sqrt (ε / 2) * lpNorm q 2 μ) * lpNorm f'' 2 μ +
              (Real.sqrt (1 / (2 * ε)) * lpNorm q 2 μ) * lpNorm f 2 μ := by ring
        _ = δ * lpNorm (-f'') 2 μ +
              (Real.sqrt (1 / (2 * ε)) * lpNorm q 2 μ) * lpNorm f 2 μ := by
              rw [hcoeff, hneg_eq]

end WantedExt.Analysis.Calculus.DirichletSupNormWanted
