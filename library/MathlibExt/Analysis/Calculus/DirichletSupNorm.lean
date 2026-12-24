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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Supremum and multiplication estimates for the interval Dirichlet Laplacian

We apply the real fundamental theorem of calculus to scalar projections of `f` and to
its real inner product with `f'`. The latter gives the energy identity in complex `L²`
viewed as a real Hilbert space.
-/

namespace WantedExt.Analysis.Calculus.DirichletSupNormWanted

open MeasureTheory Set
open scoped RealInnerProductSpace

local notation "μ₀₁" => volume.restrict (Ioo (0 : ℝ) 1)

private lemma integral_deriv_Ioo {g g' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hg : AbsolutelyContinuousOnInterval g 0 x)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 x), HasDerivAt g (g' t) t) :
    ∫ t in Ioo 0 x, g' t = g x - g 0 := by
  rw [← hg.integral_deriv_eq_sub, intervalIntegral.integral_of_le hx,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact integral_congr_ae (hd.mono fun _ ht => ht.deriv.symm)

private lemma memLp_two_of_ac {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    MemLp f 2 μ₀₁ := by
  have hc : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.continuousOn
  rw [restrict_Ioo_eq_restrict_Icc]
  exact (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Icc)).2
    (hc.norm.pow 2).integrableOn_Icc

private lemma norm_le_lpNorm_deriv {f f' : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hf₀ : f 0 = 0) (hd : ∀ᵐ t ∂μ₀₁, HasDerivAt f (f' t) t) (hf' : MemLp f' 2 μ₀₁)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖f x‖ ≤ lpNorm f' 2 μ₀₁ := by
  have : IsProbabilityMeasure μ₀₁ := ⟨by simp [Real.volume_Ioo]⟩
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) (Ioo_subset_Ioo le_rfl hx.2 :
    Ioo 0 x ⊆ Ioo 0 1)
  have hi := hf'.integrable (by norm_num)
  have hfx : f x = ∫ t in Ioo 0 x, f' t := by
    apply ext_inner_left ℝ
    intro z
    rw [← integral_inner (hi.mono_measure hμ)]
    have hproj : AbsolutelyContinuousOnInterval (fun t => ⟪z, f t⟫) 0 x :=
      (innerSL ℝ z).lipschitzWith.comp_absolutelyContinuousOnInterval (hf.mono (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hx.2))
    rw [integral_deriv_Ioo hx.1 hproj, hf₀, inner_zero_right, sub_zero]
    filter_upwards [ae_mono hμ hd] with t ht
    simpa only [inner_zero_left, add_zero] using (hasDerivAt_const t z).inner ℝ ht
  calc
    ‖f x‖ = ‖∫ t in Ioo 0 x, f' t‖ := congrArg _ hfx
    _ ≤ ∫ t in Ioo 0 x, ‖f' t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖f' t‖ ∂μ₀₁ := integral_mono_measure hμ
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi.norm
    _ = lpNorm f' 1 μ₀₁ := (lpNorm_one_eq_integral_norm hi.1).symm
    _ ≤ lpNorm f' 2 μ₀₁ := ENNReal.toReal_mono hf'.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private lemma dirichlet_energy_le {f f' f'' : ℝ → ℂ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf' : AbsolutelyContinuousOnInterval f' 0 1)
    (hd : ∀ᵐ t ∂μ₀₁, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hf'' : MemLp f'' 2 μ₀₁) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0) :
    lpNorm f' 2 μ₀₁ ^ 2 ≤ lpNorm f 2 μ₀₁ * lpNorm f'' 2 μ₀₁ := by
  have hg : AbsolutelyContinuousOnInterval (fun t => ⟪f t, f' t⟫) 0 1 :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hf'.smul (Complex.isometry_conj.lipschitzWith.comp_absolutelyContinuousOnInterval hf))
  have h := memLp_two_of_ac hf
  have h' := memLp_two_of_ac hf'
  have he : ⟪h.toLp f, hf''.toLp f''⟫ + ⟪h'.toLp f', h'.toLp f'⟫ = 0 := by
    rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _), integral_deriv_Ioo zero_le_one hg, hf₀, hf₁,
      inner_zero_left, inner_zero_left, sub_zero]
    filter_upwards [hd, h.coeFn_toLp, h'.coeFn_toLp, hf''.coeFn_toLp] with t ht ht₀ ht₁ ht₂
    rw [ht₀, ht₁, ht₂]
    exact ht.1.inner ℝ ht.2
  have hcs := abs_real_inner_le_norm (h.toLp f) (hf''.toLp f'')
  rw [eq_neg_of_add_eq_zero_left he, abs_neg, real_inner_self_abs,
    real_inner_self_eq_norm_sq, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hcs
  exact hcs

public section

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
  have hpoint {f f' f''} (h : dirichlet f f' f'') {x} (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖f x‖ ≤ lpNorm f' 2 μ := by
    obtain ⟨hf, hf', hd, -, hf₀, -⟩ := h
    exact norm_le_lpNorm_deriv hf hf₀ (hd.mono fun _ ht => ht.1) (memLp_two_of_ac hf') hx
  have henergy {f f' f''} (h : dirichlet f f' f'') :
      lpNorm f' 2 μ ^ 2 ≤ lpNorm f 2 μ * lpNorm f'' 2 μ := by
    obtain ⟨hf, hf', hd, hf'', hf₀, hf₁⟩ := h
    exact dirichlet_energy_le hf hf' hd hf'' hf₀ hf₁
  constructor
  · intro ε hε f f' f'' h
    have hc : ContinuousOn f (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using h.1.continuousOn
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).sSup_mem
      ((nonempty_Icc.mpr zero_le_one).image _)
    rw [← hmax]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpoint h hx) 2).trans ((henergy h).trans ?_)
    field_simp
    nlinarith only [sq_nonneg (ε * lpNorm f'' 2 μ - lpNorm f 2 μ)]
  intro q hq
  have hmul {f f' f''} (h : dirichlet f f' f'') :
      MemLp (q * f) 2 μ ∧ lpNorm (q * f) 2 μ ≤ lpNorm f' 2 μ * lpNorm q 2 μ := by
    have hle : ∀ᵐ t ∂μ, ‖(q * f) t‖ ≤ lpNorm f' 2 μ * ‖q t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Pi.mul_apply, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hpoint h (Ioo_subset_Icc_self ht)) (norm_nonneg _)
    have hqf := hq.of_le_mul
      (hq.aestronglyMeasurable.mul (memLp_two_of_ac h.1).aestronglyMeasurable) hle
    refine ⟨hqf, ?_⟩
    rw [← toReal_eLpNorm, ← toReal_eLpNorm (f := q), ← Lp.norm_toLp _ hqf, ← Lp.norm_toLp _ hq]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hqf.coeFn_toLp, hq.coeFn_toLp, hle] with t ht ht' hle'
    rwa [ht, ht']
  refine ⟨fun _ _ _ h => (hmul h).1, ?_⟩
  intro δ hδ
  refine ⟨lpNorm q 2 μ ^ 2 / (4 * δ), fun f f' f'' h => ?_⟩
  rw [lpNorm_neg]
  have hf := lpNorm_nonneg (f := f) (p := 2) (μ := μ)
  have hf'' := lpNorm_nonneg (f := f'') (p := 2) (μ := μ)
  apply le_of_sq_le_sq _ (by positivity)
  refine (pow_le_pow_left₀ lpNorm_nonneg (hmul h).2 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (henergy h) (sq_nonneg _)).trans ?_
  field_simp
  nlinarith only [sq_nonneg (4 * δ ^ 2 * lpNorm f'' 2 μ - lpNorm q 2 μ ^ 2 * lpNorm f 2 μ)]

end

end WantedExt.Analysis.Calculus.DirichletSupNormWanted
