/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MathlibExt.Probability.PACBayes
import Mathlib.Tactic

/-!
# Hoeffding's lemma given a σ-algebra, for a variable centred at its conditional mean

Hoeffding's lemma bounds the exponential moment of a variable with values in $[a, b]$ centred at its
mean by $e^{t^2 (b - a)^2/8}$. Does the same hold given a σ-algebra $\mathcal{G}$, when the variable
is centred at its conditional mean, so that the centred variable takes values in an interval
$[a - m, b - m]$ that depends on the point? Yes: the exponential lies below its chord on $[a, b]$,
so the conditional exponential moment is at most that of the law on $\{a, b\}$ with mean $m$, which
Hoeffding's lemma bounds.

**Setting.** $\mu$ is a finite measure on $\Omega$, $\mathcal{G}$ a sub-σ-algebra, $X$ an almost
everywhere measurable real function with values in $[a, b]$ almost everywhere, and
$m = \mu[X \mid \mathcal{G}]$ its conditional expectation.

* `condExp_exp_mul_sub_condExp_le`: for every real $t$,
  $\mu[e^{t (X - m)} \mid \mathcal{G}] \le e^{t^2 (b - a)^2/8}$ almost everywhere.

**Reading.** A variable with values in $[0, 1]$ has, given any σ-algebra, the conditional
exponential moment of $X - m$ at $t = 2$ at most $e^{1/2}$; for a variable with values in $[c, c]$
the bound is $1$ (tests).

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30, for the lemma without conditioning.
-/

@[expose] public section

namespace MathlibExt.Probability.CentredConditionalHoeffding

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Hoeffding's lemma for a law on two points -/

-- Hoeffding's lemma for the law on `{a, b}` with mean `c`, as a real inequality.
private lemma two_point_le {a b c : ℝ} (hab : a < b) (hc : c ∈ Set.Icc a b) (t : ℝ) :
    exp (-(t * c)) * (((b - c) * exp (t * a) + (c - a) * exp (t * b)) / (b - a)) ≤
      exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set p : ℝ := (c - a) / (b - a) with hp
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.2 hc.1) hba.le
  have hp1 : p ≤ 1 := (div_le_one hba).2 (by linarith [hc.2])
  -- the law on `Bool` with mass `p` at `true`, and the variable `b - a` at `true`, `0` at `false`
  set D : Measure Bool :=
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
  have hD : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp only [D, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one]
  have hint : ∀ f : Bool → ℝ, ∫ x, f x ∂D = (1 - p) * f false + p * f true := by
    intro f
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]
  set g : Bool → ℝ := fun x => if x then b - a else 0
  have hg : ∀ x, g x ∈ Set.Icc 0 (b - a) := fun x => by
    cases x <;> simp [g, hba.le]
  have h := MathlibExt.Probability.PACBayes.integral_exp_mul_sub_le D
    (measurable_of_countable g) hg (-t)
  rw [hint, hint] at h
  simp only [g, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, sub_zero, neg_sq] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring_nf))
  have e1 : exp (-t * (p * (b - a))) = exp (-(t * c)) * exp (t * a) := by
    rw [← exp_add, hp]; congr 1; field_simp; ring
  have e2 : exp (-t * (p * (b - a) - (b - a))) = exp (-(t * c)) * exp (t * b) := by
    rw [← exp_add, hp]; congr 1; field_simp; ring
  rw [e1, e2, hp]
  field_simp
  ring

/-! ### The centred conditional Hoeffding lemma -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω}

/-- **For a finite measure, a sub-σ-algebra and a variable with values in [a, b], the conditional
exponential moment of the variable centred at its conditional mean is at most e^(t²(b − a)²/8).**
Let $\mu$ be a finite measure, $\mathcal{G}$ a sub-σ-algebra and $X$ an almost everywhere measurable
real function with values in $[a, b]$ almost everywhere, and let $m = \mu[X \mid \mathcal{G}]$. Then
for every real $t$, $\mu[e^{t (X - m)} \mid \mathcal{G}] \le e^{t^2 (b - a)^2/8}$ almost everywhere.
The space need not be standard Borel, and $X - m$ takes values in $[a - m, b - m]$, an interval that
depends on the point.

Source: derived here, from Hoeffding's lemma (W. Hoeffding, 1963) without conditioning. -/
theorem condExp_exp_mul_sub_condExp_le [IsFiniteMeasure μ] (hm : m ≤ m0) {X : Ω → ℝ} {a b : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (t : ℝ) :
    μ[fun ω => exp (t * (X ω - μ[X | m] ω)) | m] ≤ᵐ[μ]
      fun _ => exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hXint : Integrable X μ := Integrable.of_mem_Icc a b hX hb
  have hexp : Integrable (fun ω => exp (t * X ω)) μ := integrable_exp_mul_of_mem_Icc hX hb
  set c : Ω → ℝ := μ[X | m] with hc
  -- the conditional mean lies in `[a, b]`
  have hca : ∀ᵐ ω ∂μ, a ≤ c ω := by
    have h := condExp_mono (m := m) (integrable_const a) hXint (hb.mono fun _ h => h.1)
    filter_upwards [h] with ω h
    rwa [condExp_const hm] at h
  have hcb : ∀ᵐ ω ∂μ, c ω ≤ b := by
    have h := condExp_mono (m := m) hXint (integrable_const b) (hb.mono fun _ h => h.2)
    filter_upwards [h] with ω h
    rwa [condExp_const hm] at h
  rcases (le_or_gt b a) with hab | hab
  · -- `a = b`: the centred variable vanishes
    have hXc : ∀ᵐ ω ∂μ, X ω - c ω = 0 := by
      filter_upwards [hb, hca, hcb] with ω h1 h2 h3
      linarith [h1.1, h1.2]
    have h1 : μ[fun ω => exp (t * (X ω - c ω)) | m] =ᵐ[μ] μ[fun _ => (1 : ℝ) | m] :=
      condExp_congr_ae (hXc.mono fun ω h => by simp [h])
    filter_upwards [h1] with ω h1
    rw [h1, condExp_const hm, ← exp_zero]
    exact exp_le_exp.2 (by positivity)
  have hba : 0 < b - a := sub_pos.2 hab
  -- the chord of `exp (t x)` on `[a, b]`
  set α := (b * exp (t * a) - a * exp (t * b)) / (b - a)
  set β := (exp (t * b) - exp (t * a)) / (b - a)
  have hchord : ∀ x ∈ Set.Icc a b, exp (t * x) ≤ α + β * x := by
    intro x hx
    have hw : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
    have h := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b))
      (div_nonneg (sub_nonneg.2 hx.2) hba.le) (div_nonneg (sub_nonneg.2 hx.1) hba.le) hw
    simp only [smul_eq_mul] at h
    have hx' : (b - x) / (b - a) * (t * a) + (x - a) / (b - a) * (t * b) = t * x := by
      field_simp
      ring
    rw [hx'] at h
    refine h.trans (le_of_eq ?_)
    simp only [α, β]
    field_simp
    ring
  have hlin : Integrable (fun ω => α + β * X ω) μ := (integrable_const α).add (hXint.const_mul β)
  have h1 : μ[fun ω => exp (t * X ω) | m] ≤ᵐ[μ] μ[fun ω => α + β * X ω | m] :=
    condExp_mono hexp hlin (hb.mono fun ω h => hchord _ h)
  have h2 : μ[fun ω => α + β * X ω | m] =ᵐ[μ] fun ω => α + β * c ω := by
    have hfun : (fun ω => α + β * X ω) = (fun _ => α) + β • X := by
      ext ω
      simp [smul_eq_mul]
    rw [hfun]
    filter_upwards [condExp_add (integrable_const α) (hXint.smul β) m, condExp_smul β X m]
      with ω h h'
    rw [h, Pi.add_apply, h', condExp_const hm]
    simp [hc]
  -- the factor `exp (-t c)` is measurable for `m` and bounded
  have hsm : StronglyMeasurable[m] fun ω => exp (-(t * c ω)) :=
    (Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_condExp.const_mul t).neg))
  have hbound : ∀ᵐ ω ∂μ, ‖exp (-(t * c ω))‖ ≤ exp (|t| * (|a| + |b|)) := by
    filter_upwards [hca, hcb] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    have : |c ω| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
    calc -(t * c ω) ≤ |t * c ω| := neg_le_abs _
      _ = |t| * |c ω| := abs_mul _ _
      _ ≤ |t| * (|a| + |b|) := mul_le_mul_of_nonneg_left this (abs_nonneg t)
  have h3 : μ[fun ω => exp (t * (X ω - c ω)) | m] =ᵐ[μ]
      fun ω => exp (-(t * c ω)) * μ[fun ω => exp (t * X ω) | m] ω := by
    have hfun : (fun ω => exp (t * (X ω - c ω))) =
        (fun ω => exp (-(t * c ω))) * fun ω => exp (t * X ω) := by
      ext ω
      simp only [Pi.mul_apply, ← exp_add]
      ring_nf
    rw [hfun]
    exact condExp_stronglyMeasurable_mul_of_bound hm hsm hexp _ hbound
  filter_upwards [h1, h2, h3, hca, hcb] with ω h1 h2 h3 hca hcb
  rw [h3]
  calc exp (-(t * c ω)) * μ[fun ω => exp (t * X ω) | m] ω
      ≤ exp (-(t * c ω)) * (α + β * c ω) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = exp (-(t * c ω)) * (((b - c ω) * exp (t * a) + (c ω - a) * exp (t * b)) / (b - a)) := by
        congr 1
        simp only [α, β]
        field_simp
        ring
    _ ≤ _ := two_point_le hab ⟨hca, hcb⟩ t

end MathlibExt.Probability.CentredConditionalHoeffding
