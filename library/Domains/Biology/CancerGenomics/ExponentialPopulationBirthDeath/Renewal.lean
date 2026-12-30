/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Exponential renewal equations

Multiplying an indefinite integral by an integrating factor solves the
renewal equation and its one-sided version. Absolute continuity allows
a merely locally integrable mean, including step contributions.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a r t B : ℝ} {f g : ℝ → ℝ}

/-- The convolution over `[0,t]` with kernel `(a+r) exp(-a s)` for `t ≥ 0`. -/
@[expose] public noncomputable def renewal (a r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a + r) * exp (-(a * t)) * ∫ s in (0 : ℝ)..t, exp (a * s) * f s

/-- Integrating a delayed function that vanishes at negative times against
a positive-rate exponential clock, at a nonnegative time. -/
public theorem integral_delayed (ha : 0 < a) (ht : 0 ≤ t) (hf : ∀ x < 0, f x = 0) :
    (∫ s, f (t - s) ∂expMeasure a) =
      a * exp (-(a * t)) * ∫ s in (0 : ℝ)..t, exp (a * s) * f s := by
  rw [integral_expMeasure_eq_setIntegral ha,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 t)
      measurableSet_Ioi Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le ht]
  · have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun x ↦ exp (a * x) * f x) t
    rw [sub_self, sub_zero] at he
    rw [← he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← mul_assoc (a * _), mul_assoc a (exp (-(a * t))), ← exp_add,
      show -(a * t) + a * (t - s) = -(a * s) by ring]
  · intro s hs
    have h : t < s := lt_of_not_ge fun h ↦ hs.2 ⟨hs.1, h⟩
    simp [hf _ (sub_neg.mpr h)]

/-- An exponential renewal equation with integrable solution on `[0,t]`
has this explicit solution for `t ≥ 0`, with arbitrary real exponents. -/
public theorem solve_renewal (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ x ≥ 0, f x = g x + renewal a r f x) :
    f t = g t + (a + r) * exp (r * t) * ∫ x in (0 : ℝ)..t, exp (-(r * x)) * g x := by
  let F (x : ℝ) := ∫ s in (0 : ℝ)..x, exp (a * s) * f s
  let p (x : ℝ) := exp (-((a + r) * x))
  have hi : IntervalIntegrable (fun s ↦ exp (a * s) * f s) volume 0 t :=
    hf.continuousOn_mul (by fun_prop)
  have hp : AbsolutelyContinuousOnInterval p 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold p; fun_prop)
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have he : (∫ x in (0 : ℝ)..t, exp (-(r * x)) * g x) = p t * F t := by
    calc
      _ = ∫ x in (0 : ℝ)..t, deriv (p * F) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hi.ae_hasDerivAt_integral] with x hx
        intro hx'
        have hd : HasDerivAt F (exp (a * x) * f x) x :=
          hx (Set.uIoc_subset_uIcc hx') _ Set.left_mem_uIcc
        have dp : HasDerivAt p (p x * (-(a + r))) x := by
          simpa [p] using (((hasDerivAt_id' x).const_mul (a + r)).neg.exp)
        rw [show deriv (p * F) x = _ from (dp.mul hd).deriv]
        have hx0 : 0 ≤ x := (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hx' :
          x ∈ Set.Icc 0 t).1
        have hg : g x = f x - (a + r) * exp (-(a * x)) * F x :=
          eq_sub_of_add_eq (h x hx0).symm
        rw [hg, mul_sub, ← mul_assoc (p x), show p x * exp (a * x) = exp (-(r * x)) by
          unfold p; rw [← exp_add]; congr 1; ring]
        have hpx : p x = exp (-(r * x)) * exp (-(a * x)) := by
          unfold p
          rw [← exp_add]
          congr 1
          ring
        rw [hpx]
        ring
      _ = _ := by rw [(hp.mul hF).integral_deriv_eq_sub]; simp [F]
  rw [he, h t ht, renewal]
  have hp' : exp (r * t) * p t = exp (-(a * t)) := by
    unfold p
    rw [← exp_add]
    congr 1
    ring
  rw [← hp']
  change g t + _ * _ * F t = _
  ring

private lemma majorant (hr : 0 < r) (B t : ℝ) :
    IntegrableOn (fun x ↦ exp (-(r * x)) * B) (Set.Ioi t) ∧
      (∫ x in Set.Ioi t, exp (-(r * x)) * B) = exp (-(r * t)) * (B / r) := by
  simp_rw [← neg_mul]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t).mul_const _, ?_⟩
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  ring

/-- Discounting a bounded measurable function at a positive rate gives an
integrable tail and an explicit bound from any starting time. -/
public theorem discount_tail (hr : 0 < r) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ B) (t : ℝ) :
    IntegrableOn (fun x ↦ exp (-(r * x)) * g x) (Set.Ioi t) ∧
      |∫ x in Set.Ioi t, exp (-(r * x)) * g x| ≤ exp (-(r * t)) * (B / r) := by
  have hd (x : ℝ) : ‖exp (-(r * x)) * g x‖ ≤ exp (-(r * x)) * B := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
  obtain ⟨hi, he⟩ := majorant hr B t
  refine ⟨hi.mono' (by fun_prop) (Eventually.of_forall hd), ?_⟩
  rw [← Real.norm_eq_abs, ← he]
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall hd)

/-- For positive `a` and `r`, suppose the renewal equation holds on the
nonnegative half-line with measurable forcing bounded in absolute value
by `B`. At any `t ≥ 0` with solution integrable on `[0,t]`, the error from
the leading exponential term is bounded independently of `t`. -/
public theorem renewal_error (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ B)
    (h : ∀ x ≥ 0, f x = g x + renewal a r f x) :
    |f t - (a + r) * (∫ x in Set.Ioi 0, exp (-(r * x)) * g x) * exp (r * t)| ≤
      B + (a + r) * (B / r) := by
  obtain ⟨hi, hd⟩ := discount_tail hr hg hb t
  have he := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((discount_tail hr hg hb 0).1.mono_set Set.Ioc_subset_Ioi_self) hi
  rw [Set.Ioc_union_Ioi_eq_Ioi ht, ← intervalIntegral.integral_of_le ht] at he
  rw [solve_renewal ht hf h, he]
  generalize (∫ x in (0 : ℝ)..t, exp (-(r * x)) * g x) = d
  generalize (∫ x in Set.Ioi t, exp (-(r * x)) * g x) = y at *
  rw [show g t + (a + r) * exp (r * t) * d - (a + r) * (d + y) * exp (r * t) =
    g t - (a + r) * (exp (r * t) * y) by ring]
  refine (abs_sub _ _).trans (add_le_add (hb _) ?_)
  rw [abs_mul, abs_of_pos (add_pos ha hr), abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- For positive `a` and `r`, a renewal inequality on the nonnegative
half-line with constant forcing `B ≥ 0` bounds `f t` by a multiple of
`exp (r * t)` for each `t ≥ 0` with `f` integrable on `[0,t]`. -/
public theorem renewal_bound (ha : 0 < a) (hr : 0 < r) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (h : ∀ x ≥ 0, f x ≤ B + renewal a r f x) :
    f t ≤ (B + (a + r) * (B / r)) * exp (r * t) := by
  let g := fun x ↦ f x - renewal a r f x
  have hg (x) (hx : 0 ≤ x) : g x ≤ B := sub_le_iff_le_add.mpr (h x hx)
  have he := solve_renewal (a := a) (r := r) (g := g) ht hf
    (fun _ _ ↦ (sub_add_cancel _ _).symm)
  have hd : (∫ x in (0 : ℝ)..t, exp (-(r * x)) * g x) ≤ B / r := by
    rw [intervalIntegral.integral_of_le ht]
    obtain ⟨hi, he⟩ := majorant hr B 0
    simp only [mul_zero, neg_zero, exp_zero, one_mul] at he
    by_cases hgi : IntegrableOn (fun x ↦ exp (-(r * x)) * g x) (Set.Ioc 0 t)
    · rw [← he]
      exact (setIntegral_mono_on hgi (hi.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        fun x hx ↦ mul_le_mul_of_nonneg_left (hg _ hx.1.le) (exp_pos _).le).trans
          (setIntegral_mono_set hi (Eventually.of_forall fun x ↦
            mul_nonneg (exp_pos _).le hB) (Eventually.of_forall fun _ h ↦ h.1))
    · rw [integral_undef hgi]
      positivity
  rw [he]
  calc
    _ ≤ B * exp (r * t) + (a + r) * exp (r * t) * (B / r) :=
      add_le_add ((hg _ ht).trans (le_mul_of_one_le_right hB
        (Real.one_le_exp (by positivity)))) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
