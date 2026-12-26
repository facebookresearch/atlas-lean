/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The $L^1$–$L^p$ convolution inequality on the additive circle -/

public section

namespace AddCircle

open MeasureTheory Measure ContinuousLinearMap Set
open scoped Convolution ENNReal NNReal

variable {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}

/-- **A power bound for one convolution integral.** On a circle $G$ of period $T>0$ with Haar
probability $m$, let $f$ be complex integrable, let $g$ be almost everywhere strongly
measurable and let $1\le p<\infty$. For each $x\in G$,

$$|(f*g)(x)|^p\le\|f\|_1^{p-1}\int_G |f(y)|\,|g(x-y)|^p\,dm(y).$$

The bound is in the extended nonnegative reals, with $0^0=1$ and $0\cdot\infty=0$.
The convolution integrates $f(y)g(x-y)$, with value zero if this is not integrable.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
private theorem eNorm_convolution_rpow_le {p : ℝ≥0} (hp : 1 ≤ p) (hf : Integrable f haarAddCircle)
    (hg : AEStronglyMeasurable g haarAddCircle) (x : AddCircle T) :
    ‖(f ⋆[mul ℂ ℂ, haarAddCircle] g) x‖ₑ ^ (p : ℝ) ≤
      eLpNorm f 1 haarAddCircle ^ ((p : ℝ) - 1) *
        ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ^ (p : ℝ) ∂haarAddCircle := by
  let m : Measure (AddCircle T) := haarAddCircle
  let ν := m.withDensity (fun y ↦ ‖f y‖ₑ)
  let k := fun y ↦ g (x - y)
  have hk : AEStronglyMeasurable k m := hg.comp_measurePreserving (m.measurePreserving_sub_left x)
  have hkν : AEStronglyMeasurable k ν := hk.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmass : ν univ = eLpNorm f 1 m := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, show ν = _ from rfl,
      withDensity_apply _ MeasurableSet.univ, restrict_univ]
  have hnorm : ‖(f ⋆[mul ℂ ℂ, m] g) x‖ₑ ≤ eLpNorm k 1 ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm hkν,
      lintegral_withDensity_eq_lintegral_mul₀ hf.aestronglyMeasurable.eNorm hk.eNorm]
    simpa only [convolution_def, mul_apply', eNorm_mul, Pi.mul_apply] using
      eNorm_integral_le_lintegral_eNorm (μ := m) (fun y ↦ f y * k y)
  have hcmp := hnorm.trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p) hkν)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := zero_lt_one.trans_le hpR
  have hpr := ENNReal.rpow_le_rpow hcmp hpos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, eLpNorm_nnreal_pow_eq_lintegral
    (by exact_mod_cast hpos.ne') hkν, ← ENNReal.rpow_mul, ENNReal.toReal_one, ENNReal.coe_toReal,
    one_div_one, show (1 - 1 / (p : ℝ)) * p = (p : ℝ) - 1 by field_simp, hmass,
    lintegral_withDensity_eq_lintegral_mul₀ hf.aestronglyMeasurable.eNorm
      (hk.eNorm.pow_const _)] at hpr
  exact hpr.trans_eq (mul_comm _ _)

/-- **Young's circle convolution estimate, including the infinite exponent.** For the Haar
probability $m$ on a circle of period $T>0$, let $f\in L^1(m)$ and $g\in L^p(m)$ be complex,
where $1\le p\le\infty$. Then $\|f*g\|_p\le\|f\|_1\|g\|_p$, where $\|h\|_q\in[0,\infty]$
denotes the extended $L^q(m)$ seminorm and $(f*g)(x)=\int f(y)g(x-y)\,dm(y)$ is taken as zero on
nonintegrable fibers.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
R. S. Laugesen, [*Harmonic Analysis Lecture Notes*](https://arxiv.org/abs/0903.3845v2),
Chapter 1, Notation (p. 9), Definition 1.10 and Theorem 1.11, (1.3) (p. 13), treats period
$2\pi$ with normalized measure. The extended-seminorm formulation for any positive period and
almost everywhere measurable representatives is proved here. -/
theorem eLpNorm_convolution_circle_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : Integrable f haarAddCircle)
    (hg : MemLp g p haarAddCircle) : eLpNorm (f ⋆[mul ℂ ℂ, haarAddCircle] g) p haarAddCircle ≤
      eLpNorm f 1 haarAddCircle * eLpNorm g p haarAddCircle := by
  let m : Measure (AddCircle T) := haarAddCircle
  have hfg := hf.aestronglyMeasurable.convolution (mul ℂ ℂ) hg.aestronglyMeasurable
  obtain rfl | ht := eq_or_ne p ∞
  · rw [eLpNorm_exponent_top hfg]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards with x
    simpa using eNorm_convolution_le (mul ℂ ℂ) (p := 1) (q := ∞) hf.aestronglyMeasurable
      hg.aestronglyMeasurable x
  lift p to ℝ≥0 using ht
  have hp' : 1 ≤ p := by exact_mod_cast hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp'
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  let M := eLpNorm f 1 m
  have hM : M ≠ ∞ := (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top
  have hpow : M ^ ((p : ℝ) - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by exact_mod_cast
    (sub_nonneg.mpr (show (1 : ℝ) ≤ p by exact_mod_cast hp'))) hM
  let K (x y : AddCircle T) := ‖f y‖ₑ * ‖g (x - y)‖ₑ ^ (p : ℝ)
  have hK : AEMeasurable (Function.uncurry K) (m.prod m) := by
    apply (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
    exact (hg.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant m m)).pow_const _
  apply (ENNReal.rpow_le_rpow_iff hpR).mp
  rw [eLpNorm_nnreal_pow_eq_lintegral hp0.ne' hfg, ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
    eLpNorm_nnreal_pow_eq_lintegral hp0.ne' hg.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, M ^ ((p : ℝ) - 1) * (∫⁻ y, K x y ∂m) ∂m :=
      lintegral_mono (eNorm_convolution_rpow_le hp' hf hg.aestronglyMeasurable)
    _ = M ^ ((p : ℝ) - 1) * ∫⁻ y, (∫⁻ x, K x y ∂m) ∂m := by
      rw [lintegral_const_mul' _ _ hpow, lintegral_lintegral_swap hK]
    _ = M ^ ((p : ℝ) - 1) * (M * ∫⁻ x, ‖g x‖ₑ ^ (p : ℝ) ∂m) := by
      congr 1
      simp only [K, lintegral_const_mul' _ _ eNorm_ne_top]
      simp_rw [show ∀ y, (∫⁻ x, ‖g (x - y)‖ₑ ^ (p : ℝ) ∂m) = ∫⁻ x, ‖g x‖ₑ ^ (p : ℝ) ∂m from
        fun y ↦ lintegral_sub_right_eq_self (fun x ↦ ‖g x‖ₑ ^ (p : ℝ)) y]
      rw [lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm]
      have hm : AEStronglyMeasurable f m := hf.aestronglyMeasurable
      simp only [M, eLpNorm_one_eq_lintegral_eNorm hm]
      rfl
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc M ^ ((p : ℝ) - 1) * M = M ^ ((p : ℝ) - 1) * M ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by exact_mod_cast
          (sub_nonneg.mpr (show (1 : ℝ) ≤ p by exact_mod_cast hp'))) zero_le_one, sub_add_cancel]

/-- **Membership and finite norm bound for circle convolution.** On the circle of positive
period $T$ with Haar probability $m$, convolving a complex integrable $f$ with a complex
$g\in L^p(m)$ gives $f*g\in L^p(m)$ and $\|f*g\|_p\le\|f\|_1\|g\|_p$ for every
$1\le p\le\infty$. At each point $x$ the convolution is $(f*g)(x)=\int f(y)g(x-y)\,dm(y)$,
with value zero on nonintegrable fibers.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
R. S. Laugesen, [*Harmonic Analysis Lecture Notes*](https://arxiv.org/abs/0903.3845v2),
Chapter 1, Notation (p. 9), Definition 1.10 and Theorem 1.11, (1.3) (p. 13), treats period
$2\pi$ with normalized measure. For arbitrary positive period and almost everywhere measurable
representatives, membership is derived here from the finite bound. -/
theorem memLp_convolution_circle {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : Integrable f haarAddCircle)
    (hg : MemLp g p haarAddCircle) : MemLp (f ⋆[mul ℂ ℂ, haarAddCircle] g) p haarAddCircle ∧
      lpNorm (f ⋆[mul ℂ ℂ, haarAddCircle] g) p haarAddCircle ≤
        lpNorm f 1 haarAddCircle * lpNorm g p haarAddCircle := by
  have h := eLpNorm_convolution_circle_le hp hf hg
  have hfin := ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top hg.eLpNorm_ne_top
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hp₀).2 (h.trans_lt hfin.lt_top), ?_⟩
  simpa only [lpNorm, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin h

end AddCircle
