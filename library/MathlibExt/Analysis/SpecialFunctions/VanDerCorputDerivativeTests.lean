/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Van der Corput's first- and second-derivative tests

For a real phase $\varphi$ on a compact interval $[a, b]$ we bound the oscillatory integral
$\int_a^b e^{i\varphi(x)}\,dx$ in terms of lower bounds for $|\varphi'|$ or $|\varphi''|$,
uniformly in the interval:

* **First-derivative test.** If $\varphi'$ is continuous and monotone with
  $|\varphi'| \ge \lambda > 0$, the integral has modulus at most $2/\lambda$.
* **Second-derivative test.** If $\varphi''$ is continuous with $|\varphi''| \ge r > 0$,
  the integral has modulus at most $6/\sqrt{r}$.
* **Amplitude versions.** For a continuously differentiable amplitude $g$, the integral of
  $g(x)\,e^{i\varphi(x)}$ obeys the same bounds multiplied by
  $|g(b)| + \int_a^b |g'(x)|\,dx$.

The first-derivative test needs no differentiability of $1/\varphi'$: writing
$e^{i\varphi} = (1/\varphi') \cdot \varphi' e^{i\varphi}$, a layer-cake decomposition of the
monotone factor $1/|\varphi'|$ reduces the integral to an average of integrals of
$\varphi' e^{i\varphi}$ over subintervals, each of modulus at most $2$ (this is the second
mean value theorem in integrated form). This gives the constant $2/\lambda$. The
second-derivative test splits $[a, b]$ into the subinterval where $|\varphi'| \le \sqrt{r}$,
of length at most $2/\sqrt{r}$, and at most two intervals where the first-derivative test
applies with $\lambda = \sqrt{r}$; the three pieces contribute at most $6/\sqrt{r}$. The
amplitude versions follow by integrating by parts against the primitive
$x \mapsto \int_a^x e^{i\varphi}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (§6, proof of Lemma 6.2)][guth2024largevalues], who apply the first- and second-derivative
  bounds and refer for them to Montgomery's lectures
* [Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis* (Chapter 3, Lemmas 1 and 2)][montgomery1994tenlectures] (not read; unverified)
-/

noncomputable section

namespace MathlibExt.Analysis.VanDerCorputDerivativeTests

open MeasureTheory Complex Set

private lemma norm_integral_mul_le_of_monotoneOn {a b H M C : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} {u : ℝ → ℂ} (hh : Continuous h) (hu : Continuous u) (huC : ∀ x, ‖u x‖ ≤ C)
    (hmono : MonotoneOn h (Icc a b) ∨ AntitoneOn h (Icc a b))
    (h0 : ∀ x ∈ Icc a b, 0 ≤ h x) (hH : ∀ x ∈ Icc a b, h x ≤ H)
    (hM : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ‖∫ x in c..d, u x‖ ≤ M) :
    ‖∫ x in a..b, (h x : ℂ) * u x‖ ≤ M * H := by
  have hM0 : 0 ≤ M := by simpa using hM a a le_rfl le_rfl hab
  have hH0 : 0 ≤ H := (h0 a ⟨le_rfl, hab⟩).trans (hH a ⟨le_rfl, hab⟩)
  set G : ℝ → ℝ → ℂ := fun x t => if t < h x then u x else 0 with hG
  have hlayer : ∀ x ∈ Icc a b, (h x : ℂ) * u x = ∫ t in Ioc 0 H, G x t := by
    intro x hx
    have e1 : (fun t => G x t) = (Iio (h x)).indicator (fun _ => u x) := by
      ext t; simp [G, Set.indicator, Set.mem_Iio]
    have e2 : Iio (h x) ∩ Ioc 0 H = Ioo 0 (h x) := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans (hH x hx)⟩
    rw [e1, integral_indicator_const _ measurableSet_Iio, Measure.real,
      Measure.restrict_apply measurableSet_Iio, e2, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (h0 x hx), Complex.real_smul]
  have hmeas : Measurable (Function.uncurry G) := by
    refine Measurable.ite ?_ (hu.measurable.comp measurable_fst) measurable_const
    exact measurableSet_lt measurable_snd (hh.measurable.comp measurable_fst)
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 H))) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    rintro ⟨x, t⟩
    simp only [Function.uncurry_apply_pair, G]
    split_ifs
    · exact huC x
    · simpa using (norm_nonneg (u x)).trans (huC x)
  -- the integral over each superlevel set is an integral over a subinterval
  have hlevel : ∀ t, ‖∫ x in Ioc a b, G x t‖ ≤ M := by
    intro t
    set A := Ioc a b ∩ {x | t < h x} with hA
    have hGA : ∫ x in Ioc a b, G x t = ∫ x in A, u x := by
      rw [hA, ← integral_indicator (measurableSet_Ioc), ← integral_indicator
        (measurableSet_Ioc.inter (measurableSet_lt measurable_const hh.measurable))]
      congr 1; ext x
      simp only [Set.indicator, mem_inter_iff, mem_ofPred_eq, G]
      split_ifs <;> simp_all
    rw [hGA]
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · simpa [hAe] using hM0
    have hAsub : A ⊆ Icc a b := fun x hx => Ioc_subset_Icc_self hx.1
    have hbdd : BddBelow A := ⟨a, fun x hx => (hAsub hx).1⟩
    have hbdd' : BddAbove A := ⟨b, fun x hx => (hAsub hx).2⟩
    set c := sInf A
    set d := sSup A
    have hcd : c ≤ d := csInf_le_csSup hAne hbdd hbdd'
    obtain ⟨y, hy⟩ := hAne
    have hac : a ≤ c := le_csInf ⟨y, hy⟩ fun x hx => (hAsub hx).1
    have hdb : d ≤ b := csSup_le ⟨y, hy⟩ fun x hx => (hAsub hx).2
    have hIoo : Ioo c d ⊆ A := by
      intro z hz
      obtain ⟨x, hxA, hxz⟩ := exists_lt_of_csInf_lt ⟨y, hy⟩ hz.1
      obtain ⟨w, hwA, hzw⟩ := exists_lt_of_lt_csSup ⟨y, hy⟩ hz.2
      have hzI : z ∈ Ioc a b := ⟨hxA.1.1.trans hxz, hzw.le.trans hwA.1.2⟩
      refine ⟨hzI, ?_⟩
      rcases hmono with hm | hm
      · exact lt_of_lt_of_le hxA.2 (hm (hAsub hxA) (Ioc_subset_Icc_self hzI) hxz.le)
      · exact lt_of_lt_of_le hwA.2 (hm (Ioc_subset_Icc_self hzI) (hAsub hwA) hzw.le)
    have hAIcc : A ⊆ Icc c d := subset_Icc_csInf_csSup hbdd hbdd'
    have hae : A =ᵐ[volume] Ioc c d := by
      refine (ae_eq_set).2 ⟨?_, ?_⟩
      · refine measure_mono_null (t := {c}) ?_ (measure_singleton c)
        intro x hx
        have h1 := hAIcc hx.1
        by_contra hxc
        exact hx.2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hxc), h1.2⟩
      · refine measure_mono_null (t := {d}) ?_ (measure_singleton d)
        intro x hx
        by_contra hxd
        exact hx.2 (hIoo ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxd⟩)
    rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hcd]
    exact hM c d hac hcd hdb
  calc ‖∫ x in a..b, (h x : ℂ) * u x‖
      = ‖∫ x in Ioc a b, ∫ t in Ioc 0 H, G x t‖ := by
        rw [intervalIntegral.integral_of_le hab,
          setIntegral_congr_fun measurableSet_Ioc fun x hx => hlayer x (Ioc_subset_Icc_self hx)]
    _ = ‖∫ t in Ioc 0 H, ∫ x in Ioc a b, G x t‖ := by rw [integral_integral_swap hint]
    _ ≤ M * volume.real (Ioc 0 H) :=
        norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun t _ => hlevel t
    _ = M * H := by simp [Measure.real, Real.volume_Ioc, hH0]

private def clampIcc (a b x : ℝ) : ℝ := max a (min x b)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp [clampIcc, min_eq_left hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma pos_or_neg_of_le_abs {a b r : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Icc a b)) (hlow : ∀ x ∈ Icc a b, r ≤ |f x|) :
    (∀ x ∈ Icc a b, 0 < f x) ∨ (∀ x ∈ Icc a b, f x < 0) := by
  have hne : ∀ x ∈ Icc a b, f x ≠ 0 := fun x hx h0 => by
    have := hlow x hx; rw [h0, abs_zero] at this; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hcon
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc (hf.mono hsub)
    (show (0 : ℝ) ∈ uIcc (f x) (f y) from mem_uIcc.2 (Or.inl ⟨hfx, hfy⟩))
  exact hne z (hsub hz) hfz

private lemma continuousOn_exp_mul_I {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) :
    ContinuousOn (fun x => exp (φ x * I)) (Icc a b) := by
  have hφc : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  exact ((continuous_ofReal.comp_continuousOn hφc).mul continuousOn_const).cexp

-- First derivative test with constant 2, for a positive derivative.
private lemma norm_integral_exp_le_of_deriv_pos {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'c : ContinuousOn φ' (Icc a b))
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hlow : ∀ x ∈ Icc a b, lam ≤ φ' x) :
    ‖∫ x in a..b, exp (φ x * I)‖ ≤ 2 / lam := by
  have hpos : ∀ x ∈ Icc a b, 0 < φ' x := fun x hx => hlam.trans_le (hlow x hx)
  have hφc : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  set p := clampIcc a b with hp
  have hpc : Continuous p := continuous_clampIcc a b
  have hpm : ∀ x, p x ∈ Icc a b := clampIcc_mem hab
  have hφ'p : Continuous fun x => φ' (p x) := hφ'c.comp_continuous hpc hpm
  have hφp : Continuous fun x => φ (p x) := hφc.comp_continuous hpc hpm
  set h : ℝ → ℝ := fun x => (φ' (p x))⁻¹ with hh
  set u : ℝ → ℂ := fun x => (φ' (p x) : ℂ) * exp (φ (p x) * I) with hu
  have hhc : Continuous h := hφ'p.inv₀ fun x => (hpos _ (hpm x)).ne'
  have huc : Continuous u :=
    (continuous_ofReal.comp hφ'p).mul ((continuous_ofReal.comp hφp).mul continuous_const).cexp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'c
  have huC : ∀ x, ‖u x‖ ≤ C := fun x => by
    simpa [u, norm_exp_ofReal_mul_I] using hC _ (hpm x)
  have hhmono : MonotoneOn h (Icc a b) ∨ AntitoneOn h (Icc a b) := by
    rcases hmono with hm | hm
    · refine Or.inr fun x hx y hy hxy => ?_
      simp only [h, clampIcc_of_mem hx, clampIcc_of_mem hy, p]
      exact inv_anti₀ (hpos x hx) (hm hx hy hxy)
    · refine Or.inl fun x hx y hy hxy => ?_
      simp only [h, clampIcc_of_mem hx, clampIcc_of_mem hy, p]
      exact inv_anti₀ (hpos y hy) (hm hx hy hxy)
  have h0 : ∀ x ∈ Icc a b, 0 ≤ h x := fun x hx => inv_nonneg.2 (hpos _ (hpm x)).le
  have hH : ∀ x ∈ Icc a b, h x ≤ lam⁻¹ := fun x hx => inv_anti₀ hlam (hlow _ (hpm x))
  have hM : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ‖∫ x in c..d, u x‖ ≤ 2 := by
    intro c d hac hcd hdb
    have hsub : uIcc c d ⊆ Icc a b := by
      rw [uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb
    have hderiv : ∀ x ∈ uIcc c d, HasDerivAt (fun x => exp (φ x * I))
        (exp (φ x * I) * (φ' x * I)) x := fun x hx =>
      (((hφ x (hsub hx)).ofReal_comp).mul_const I).cexp
    have hcont : ContinuousOn (fun x => exp (φ x * I) * (φ' x * I)) (uIcc c d) :=
      ((continuousOn_exp_mul_I hφ).mul
        ((continuous_ofReal.comp_continuousOn hφ'c).mul continuousOn_const)).mono hsub
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hcongr : ∫ x in c..d, u x = ∫ x in c..d, -I * (exp (φ x * I) * (φ' x * I)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      simp only [u, p, clampIcc_of_mem (hsub hx)]
      linear_combination (exp (↑(φ x) * I) * ↑(φ' x)) * I_sq
    rw [hcongr, intervalIntegral.integral_const_mul, hFTC, norm_mul, norm_neg, norm_I, one_mul]
    calc ‖exp (φ d * I) - exp (φ c * I)‖ ≤ ‖exp (φ d * I)‖ + ‖exp (φ c * I)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num
  have hrw : ∫ x in a..b, exp (φ x * I) = ∫ x in a..b, (h x : ℂ) * u x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have hne : (φ' x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos x hx).ne'
    simp only [h, u, p, clampIcc_of_mem hx, ofReal_inv]
    field_simp
  rw [hrw]
  calc _ ≤ 2 * lam⁻¹ := norm_integral_mul_le_of_monotoneOn hab hhc huc huC hhmono h0 hH hM
    _ = 2 / lam := by rw [div_eq_mul_inv]

/-- **Van der Corput's first-derivative test.** Let $a \le b$ and $\lambda > 0$, and let
$\varphi$ be a real function on $[a, b]$ whose derivative $\varphi'$ is continuous and
monotone (increasing or decreasing) with $|\varphi'(x)| \ge \lambda$ on $[a, b]$. Then
$$\left|\int_a^b e^{i\varphi(x)}\,dx\right| \le \frac{2}{\lambda}.$$ -/
public theorem norm_integral_exp_le_of_deriv_monotone {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'c : ContinuousOn φ' (Set.Icc a b))
    (hmono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b))
    (hlow : ∀ x ∈ Set.Icc a b, lam ≤ |φ' x|) :
    ‖∫ x in a..b, exp (φ x * I)‖ ≤ 2 / lam := by
  rcases pos_or_neg_of_le_abs hlam hφ'c hlow with hpos | hneg
  · exact norm_integral_exp_le_of_deriv_pos hab hlam hφ hφ'c hmono fun x hx => by
      simpa [abs_of_pos (hpos x hx)] using hlow x hx
  · have key := norm_integral_exp_le_of_deriv_pos (φ := fun x => -φ x) (φ' := fun x => -φ' x)
      hab hlam (fun x hx => (hφ x hx).neg) hφ'c.neg (hmono.symm.imp (fun h => h.neg) fun h => h.neg)
      fun x hx => by simpa [abs_of_neg (hneg x hx)] using hlow x hx
    have hconj : ∫ x in a..b, exp (φ x * I) =
        (starRingEnd ℂ) (∫ x in a..b, exp (((fun x => -φ x) x : ℝ) * I)) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [← exp_conj, map_mul, map_neg, conj_ofReal, conj_I, ofReal_neg]
      ring_nf
    rw [hconj, RCLike.norm_conj]
    exact key

-- The first derivative test with the lower bound assumed only on the open interval.
private lemma norm_integral_exp_le_of_deriv_monotone_Ioo {a b lam : ℝ} (hab : a ≤ b)
    (hlam : 0 < lam) {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'c : ContinuousOn φ' (Icc a b))
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hlow : ∀ x ∈ Ioo a b, lam ≤ |φ' x|) :
    ‖∫ x in a..b, exp (φ x * I)‖ ≤ 2 / lam := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  refine norm_integral_exp_le_of_deriv_monotone hab hlam hφ hφ'c hmono fun x hx => ?_
  rw [← closure_Ioo hlt.ne] at hx
  refine le_on_closure hlow continuousOn_const ?_ hx
  rw [closure_Ioo hlt.ne]; exact hφ'c.abs

/-- **Van der Corput's second-derivative test.** Let $a \le b$ and $r > 0$, and let
$\varphi$ be a real function on $[a, b]$, twice differentiable there, whose second derivative
$\varphi''$ is continuous with $|\varphi''(x)| \ge r$ on $[a, b]$. Then
$$\left|\int_a^b e^{i\varphi(x)}\,dx\right| \le \frac{6}{\sqrt{r}}.$$ -/
public theorem norm_integral_exp_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''c : ContinuousOn φ'' (Set.Icc a b))
    (hlow : ∀ x ∈ Set.Icc a b, r ≤ |φ'' x|) :
    ‖∫ x in a..b, exp (φ x * I)‖ ≤ 6 / Real.sqrt r := by
  have hφ'c : ContinuousOn φ' (Icc a b) := fun x hx => (hφ' x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b) := by
    rcases pos_or_neg_of_le_abs hr hφ''c hlow with h | h
    · refine Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ'') (convex_Icc a b) hφ'c
        (fun x hx => ?_) fun x hx => ?_)
      · rw [interior_Icc] at hx; exact (hφ' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      · rw [interior_Icc] at hx; exact (h x (Ioo_subset_Icc_self hx)).le
    · refine Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ'') (convex_Icc a b) hφ'c
        (fun x hx => ?_) fun x hx => ?_)
      · rw [interior_Icc] at hx; exact (hφ' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      · rw [interior_Icc] at hx; exact (h x (Ioo_subset_Icc_self hx)).le
  -- the derivative moves at speed at least `r`
  have hsep : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → r * (y - x) ≤ |φ' y - φ' x| := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt
      (hφ'c.mono (Icc_subset_Icc hx.1 hy.2))
      fun z hz => hφ' z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    have hξI : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
    have hyx : 0 < y - x := sub_pos.2 hlt
    have : φ' y - φ' x = φ'' ξ * (y - x) := by rw [hξeq]; field_simp
    rw [this, abs_mul, abs_of_pos hyx]
    exact mul_le_mul_of_nonneg_right (hlow ξ hξI) hyx.le
  set δ := Real.sqrt r with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 hr
  have hδδ : δ * δ = r := Real.mul_self_sqrt hr.le
  have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Ioo c d, δ ≤ |φ' x|) →
      ‖∫ x in c..d, exp (φ x * I)‖ ≤ 2 / δ := by
    intro c d hac hcd hdb hl
    have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    exact norm_integral_exp_le_of_deriv_monotone_Ioo hcd hδ (fun x hx => hφ x (hs hx))
      (hφ'c.mono hs) (hmono.imp (fun h => h.mono hs) fun h => h.mono hs) hl
  set T := Icc a b ∩ {x | |φ' x| ≤ δ} with hT
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · have := hsub a b le_rfl hab le_rfl fun x hx => by
      by_contra hcon
      have : x ∈ T := ⟨Ioo_subset_Icc_self hx, (not_le.1 hcon).le⟩
      simp [hTe] at this
    exact this.trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hTsub : T ⊆ Icc a b := inter_subset_left
  have hbdd : BddBelow T := ⟨a, fun x hx => (hTsub hx).1⟩
  have hbdd' : BddAbove T := ⟨b, fun x hx => (hTsub hx).2⟩
  set c₁ := sInf T
  set c₂ := sSup T
  obtain ⟨y₀, hy₀⟩ := hTne
  have hac : a ≤ c₁ := le_csInf ⟨y₀, hy₀⟩ fun x hx => (hTsub hx).1
  have hcc : c₁ ≤ c₂ := csInf_le_csSup ⟨y₀, hy₀⟩ hbdd hbdd'
  have hcb : c₂ ≤ b := csSup_le ⟨y₀, hy₀⟩ fun x hx => (hTsub hx).2
  -- the set where the derivative is small is short
  have hlen : c₂ - c₁ ≤ 2 * δ / r := by
    have hpair : ∀ x ∈ T, ∀ y ∈ T, y - 2 * δ / r ≤ x := by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · have h1 := hsep x (hTsub hx) y (hTsub hy) hxy
        have hx2 : |φ' x| ≤ δ := hx.2
        have hy2 : |φ' y| ≤ δ := hy.2
        have h2 : |φ' y - φ' x| ≤ 2 * δ := by have := abs_sub (φ' y) (φ' x); linarith
        have h3 : y - x ≤ 2 * δ / r := by rw [le_div_iff₀ hr]; nlinarith
        linarith
      · have : 0 ≤ 2 * δ / r := by positivity
        linarith
    have : ∀ y ∈ T, y - 2 * δ / r ≤ c₁ := fun y hy => le_csInf ⟨y₀, hy₀⟩ fun x hx => hpair x hx y hy
    have : c₂ - 2 * δ / r ≤ c₁ := by
      rw [sub_le_iff_le_add]
      exact csSup_le ⟨y₀, hy₀⟩ fun y hy => by linarith [this y hy]
    linarith
  have hleft : ‖∫ x in a..c₁, exp (φ x * I)‖ ≤ 2 / δ := by
    refine hsub a c₁ le_rfl hac (hcc.trans hcb) fun x hx => ?_
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans (hcc.trans hcb)⟩
    have := notMem_of_lt_csInf hx.2 hbdd
    by_contra hcon
    exact this ⟨hxI, (not_le.1 hcon).le⟩
  have hright : ‖∫ x in c₂..b, exp (φ x * I)‖ ≤ 2 / δ := by
    refine hsub c₂ b (hac.trans hcc) hcb le_rfl fun x hx => ?_
    have hxI : x ∈ Icc a b := ⟨(hac.trans hcc).trans hx.1.le, hx.2.le⟩
    have := notMem_of_csSup_lt hx.1 hbdd'
    by_contra hcon
    exact this ⟨hxI, (not_le.1 hcon).le⟩
  have hmid : ‖∫ x in c₁..c₂, exp (φ x * I)‖ ≤ 2 * δ / r := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x _ => ?_).trans ?_
    · exact (norm_exp_ofReal_mul_I (φ x)).le
    · rw [one_mul, abs_of_nonneg (sub_nonneg.2 hcc)]; exact hlen
  have hcont := continuousOn_exp_mul_I hφ
  have hii : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun x => exp (φ x * I)) volume c d := fun c d hac hcd hdb =>
    (hcont.mono (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii a c₁ le_rfl hac (hcc.trans hcb))
      (hii c₁ b hac (hcc.trans hcb) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hii c₁ c₂ hac hcc hcb)
      (hii c₂ b (hac.trans hcc) hcb le_rfl)]
  have hδr : 2 * δ / r = 2 / δ := by rw [← hδδ]; field_simp
  calc _ ≤ ‖∫ x in a..c₁, exp (φ x * I)‖ + (‖∫ x in c₁..c₂, exp (φ x * I)‖
        + ‖∫ x in c₂..b, exp (φ x * I)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 2 / δ + (2 * δ / r + 2 / δ) := by gcongr
    _ = 6 / δ := by rw [hδr]; ring

-- Integration by parts against a primitive that is uniformly bounded on initial segments.
private lemma norm_integral_mul_le_of_primitive {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hF : ∀ x ∈ Icc a b, ‖∫ y in a..x, f y‖ ≤ C)
    {g g' : ℝ → ℂ} (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Icc a b)) :
    ‖∫ x in a..b, g x * f x‖ ≤ C * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  set p := clampIcc a b with hp
  have hpm : ∀ x, p x ∈ Icc a b := clampIcc_mem hab
  set f₁ : ℝ → ℂ := fun x => f (p x) with hf₁
  have hf₁c : Continuous f₁ := hf.comp_continuous (continuous_clampIcc a b) hpm
  set F : ℝ → ℂ := fun x => ∫ y in a..x, f₁ y with hFdef
  have hFd : ∀ x, HasDerivAt F (f₁ x) x := fun x =>
    (hf₁c.integral_hasStrictDerivAt a x).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hFb : ∀ x ∈ Icc a b, ‖F x‖ ≤ C := by
    intro x hx
    have : F x = ∫ y in a..x, f y := intervalIntegral.integral_congr fun y hy => by
      simp only [f₁, p, clampIcc_of_mem (uIcc_subset_Icc ⟨le_rfl, hab⟩ hx hy)]
    rw [this]; exact hF x hx
  have hC : 0 ≤ C := (norm_nonneg _).trans (hFb a ⟨le_rfl, hab⟩)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := g) (v := F) (u' := g')
    (v' := f₁) (fun x hx => hg x (by rwa [uIcc_of_le hab] at hx)) (fun x _ => hFd x)
    (hg'c.intervalIntegrable_of_Icc hab) (hf₁c.intervalIntegrable a b)
  have hrw : ∫ x in a..b, g x * f x = ∫ x in a..b, g x * f₁ x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hab] at hx
      simp only [f₁, p, clampIcc_of_mem hx]
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [hrw, hibp, hFa, mul_zero, sub_zero]
  have hint1 : IntervalIntegrable (fun x => ‖g' x * F x‖) volume a b :=
    (hg'c.mul hFc.continuousOn).norm.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x => ‖g' x‖ * C) volume a b :=
    (hg'c.norm.mul continuousOn_const).intervalIntegrable_of_Icc hab
  calc ‖g b * F b - ∫ x in a..b, g' x * F x‖
      ≤ ‖g b * F b‖ + ‖∫ x in a..b, g' x * F x‖ := norm_sub_le _ _
    _ ≤ ‖g b‖ * C + ∫ x in a..b, ‖g' x‖ * C := by
        gcongr
        · rw [norm_mul]; gcongr; exact hFb b ⟨hab, le_rfl⟩
        · refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
            (intervalIntegral.integral_mono_on hab hint1 hint2 fun x hx => ?_)
          rw [norm_mul]; gcongr; exact hFb x hx
    _ = C * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
        rw [intervalIntegral.integral_mul_const]; ring

/-- **First-derivative test with an amplitude.** Let $a \le b$ and $\lambda > 0$, let
$\varphi$ be a real function on $[a, b]$ whose derivative is continuous and monotone with
$|\varphi'| \ge \lambda$ on $[a, b]$, and let $g$ be a complex function on $[a, b]$ with a
continuous derivative $g'$. Then
$$\left|\int_a^b g(x)\,e^{i\varphi(x)}\,dx\right| \le
  \frac{2}{\lambda}\left(|g(b)| + \int_a^b |g'(x)|\,dx\right).$$ -/
public theorem norm_integral_mul_exp_le_of_deriv_monotone {a b lam : ℝ} (hab : a ≤ b)
    (hlam : 0 < lam)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'c : ContinuousOn φ' (Set.Icc a b))
    (hmono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b))
    (hlow : ∀ x ∈ Set.Icc a b, lam ≤ |φ' x|)
    {g g' : ℝ → ℂ} (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Set.Icc a b)) :
    ‖∫ x in a..b, g x * exp (φ x * I)‖ ≤ 2 / lam * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  refine norm_integral_mul_le_of_primitive hab (continuousOn_exp_mul_I hφ) (fun x hx => ?_)
    hg hg'c
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  exact norm_integral_exp_le_of_deriv_monotone hx.1 hlam (fun y hy => hφ y (hs hy))
    (hφ'c.mono hs) (hmono.imp (fun h => h.mono hs) fun h => h.mono hs)
    fun y hy => hlow y (hs hy)

/-- **Second-derivative test with an amplitude.** Let $a \le b$ and $r > 0$, let $\varphi$
be a real function on $[a, b]$, twice differentiable there, with continuous second derivative
satisfying $|\varphi''| \ge r$ on $[a, b]$, and let $g$ be a complex function on $[a, b]$
with a continuous derivative $g'$. Then
$$\left|\int_a^b g(x)\,e^{i\varphi(x)}\,dx\right| \le
  \frac{6}{\sqrt{r}}\left(|g(b)| + \int_a^b |g'(x)|\,dx\right).$$ -/
public theorem norm_integral_mul_exp_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''c : ContinuousOn φ'' (Set.Icc a b))
    (hlow : ∀ x ∈ Set.Icc a b, r ≤ |φ'' x|)
    {g g' : ℝ → ℂ} (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Set.Icc a b)) :
    ‖∫ x in a..b, g x * exp (φ x * I)‖ ≤ 6 / Real.sqrt r * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  refine norm_integral_mul_le_of_primitive hab (continuousOn_exp_mul_I hφ) (fun x hx => ?_)
    hg hg'c
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  exact norm_integral_exp_le_of_second_deriv hx.1 hr (fun y hy => hφ y (hs hy))
    (fun y hy => hφ' y (hs hy)) (hφ''c.mono hs) fun y hy => hlow y (hs hy)

end MathlibExt.Analysis.VanDerCorputDerivativeTests
