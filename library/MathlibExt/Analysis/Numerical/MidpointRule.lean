/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Numerical.QuadratureRule

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error of the midpoint rule

The midpoint rule approximates $\int_a^b f(x)\,dx$ by $(b - a) f(c)$, where $c = (a + b)/2$ is the
midpoint of $[a, b]$. For $a < b$ and $f$ with a continuous second derivative on $[a, b]$, its error
is $\frac{(b - a)^3}{24} f''(\xi)$ for some $\xi$ strictly between $a$ and $b$, and the rule is
exact for polynomials of degree at most $1$.

## Main definitions

* `MetaMathlibExt.QuadratureRule.midpoint`: the midpoint rule on $[a, b]$, as a quadrature rule
  with one node.

## Main statements

* `MetaMathlibExt.QuadratureRule.midpoint_eval`: the midpoint rule gives
  $(b - a) f((a + b)/2)$.
* `MetaMathlibExt.exists_integral_sub_midpoint_eq`: the error formula.
* `MetaMathlibExt.QuadratureRule.midpoint_exactUpTo_one`: the midpoint rule integrates every
  polynomial of degree at most $1$ exactly.

## Implementation notes

The second derivative is `iteratedDeriv 2 f`, as in `main`'s
`MathlibExt/Analysis/Numerical/CenteredSecondDifference.lean`; at the interior point $\xi$ it is
the second derivative of $f$. With $c = (a + b)/2$ and $h = (b - a)/2$, the proof applies Cauchy's
mean value theorem to $t \mapsto \int_{c - t}^{c + t} f - 2 t f(c)$ and $t^3$ on $[0, h]$, then to
the symmetric second difference $s \mapsto f(c + s) + f(c - s) - 2 f(c)$ and $s^2$, and finally the
mean value theorem to $f'$. The source argues instead with the tangent line at $c$, Taylor's formula
and the mean value theorem for integrals. Exactness is stated for the constant weight $1$, that
is, for the ordinary integral.

## References

* [D. Levy, *Introduction to Numerical Analysis* (§6.1, pp. 102–104)][levy2021numerical]
-/

@[expose] public section

open Set Filter Topology intervalIntegral MeasureTheory
open scoped Interval

namespace MetaMathlibExt

-- The symmetric second difference of a function with a first and a second derivative on
-- `[c - η, c + η]` is `η ^ 2` times the second derivative at a point strictly inside.
private theorem symmetric_second_difference {f : ℝ → ℝ} {c η : ℝ} (hη : 0 < η)
    (hf : ∀ y ∈ Icc (c - η) (c + η), HasDerivAt f (deriv f y) y)
    (hf' : ∀ y ∈ Icc (c - η) (c + η), HasDerivAt (deriv f) (deriv (deriv f) y) y) :
    ∃ ξ ∈ Ioo (c - η) (c + η), f (c + η) + f (c - η) - 2 * f c = η ^ 2 * deriv (deriv f) ξ := by
  have hφd : ∀ s ∈ Icc 0 η, HasDerivAt (fun s => f (c + s) + f (c - s) - 2 * f c)
      (deriv f (c + s) - deriv f (c - s)) s := by
    intro s hs
    have h1 : c + s ∈ Icc (c - η) (c + η) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : c - s ∈ Icc (c - η) (c + η) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ((((hf _ h1).comp_const_add c s).add ((hf _ h2).comp_const_sub c s)).sub_const
      (2 * f c)).congr_deriv (by ring)
  obtain ⟨s, hs, hs_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun s => f (c + s) + f (c - s) - 2 * f c) (fun s => deriv f (c + s) - deriv f (c - s)) hη
    (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hφd s (Ioo_subset_Icc_self hs))
    (fun s => s ^ 2) (fun s => 2 * s) (continuous_pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
  have hsub : ∀ y ∈ Icc (c - s) (c + s), y ∈ Icc (c - η) (c + η) := fun y hy =>
    ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.2]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f))
    (by linarith [hs.1] : c - s < c + s)
    (fun y hy => (hf' y (hsub y hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf' y (hsub y (Ioo_subset_Icc_self hy)))
  refine ⟨ξ, ⟨by linarith [hξ.1, hs.2], by linarith [hξ.2, hs.2]⟩, ?_⟩
  have hs0 : s ≠ 0 := hs.1.ne'
  rw [hξ_eq, show c + s - (c - s) = 2 * s by ring]
  simp only [add_zero, sub_zero, zero_pow two_ne_zero] at hs_eq
  field_simp
  linear_combination -hs_eq

/-- **Error of the midpoint rule.** Let $a < b$ and let $f$ have a continuous second derivative on
$[a, b]$. Then for some $\xi$ with $a < \xi < b$,

$$\int_a^b f(x)\,dx - (b - a)\, f\Bigl(\frac{a + b}{2}\Bigr) = \frac{(b - a)^3}{24}\, f''(\xi).$$

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.1, (6.4) and (6.6),
pp. 102–104)][levy2021numerical]. -/
theorem exists_integral_sub_midpoint_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x) - (b - a) * f ((a + b) / 2) =
      (b - a) ^ 3 / 24 * iteratedDeriv 2 f ξ := by
  set c := (a + b) / 2 with hc
  set h := (b - a) / 2 with hh
  have hh0 : 0 < h := by simp only [hh]; linarith
  have ha : a = c - h := by simp only [hc, hh]; ring
  have hb : b = c + h := by simp only [hc, hh]; ring
  have hfo : ContDiffOn ℝ (1 + 1) f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  obtain ⟨hd1, -, hd2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 hfo
  have hd2' : DifferentiableOn ℝ (deriv f) (Ioo a b) := hd2.differentiableOn one_ne_zero
  have D1 : ∀ y ∈ Ioo a b, HasDerivAt f (deriv f y) y := fun y hy =>
    ((hd1 y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have D2 : ∀ y ∈ Ioo a b, HasDerivAt (deriv f) (deriv (deriv f) y) y := fun y hy =>
    ((hd2' y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have C0 : ContinuousOn f (Icc a b) := hf.continuousOn
  have hint : IntervalIntegrable f volume a b := C0.intervalIntegrable_of_Icc hab.le
  have hcmem : c ∈ [[a, b]] := by
    rw [uIcc_of_le hab.le]; exact ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun u => ∫ x in c..u, f x with hF
  have hFc : ContinuousOn F (Icc a b) := by
    have := continuousOn_primitive_interval' hint hcmem
    rwa [uIcc_of_le hab.le] at this
  have hFd : ∀ u ∈ Ioo a b, HasDerivAt F (f u) u := by
    intro u hu
    have humem : u ∈ [[a, b]] := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hu
    exact integral_hasDerivAt_right (hint.mono_set (uIcc_subset_uIcc hcmem humem))
      ((C0.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (D1 u hu).continuousAt
  have m1 : MapsTo (fun t => c + t) (Icc 0 h) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : MapsTo (fun t => c - t) (Icc 0 h) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hGc : ContinuousOn (fun t => F (c + t) - F (c - t) - 2 * t * f c) (Icc 0 h) :=
    ((hFc.comp (by fun_prop) m1).sub (hFc.comp (by fun_prop) m2)).sub (by fun_prop)
  have hGd : ∀ t ∈ Ioo 0 h, HasDerivAt (fun t => F (c + t) - F (c - t) - 2 * t * f c)
      (f (c + t) + f (c - t) - 2 * f c) t := by
    intro t ht
    have m1 : c + t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have m2 : c - t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((((hFd _ m1).comp_const_add c t).sub ((hFd _ m2).comp_const_sub c t)).sub
      (((hasDerivAt_id t).const_mul 2).mul_const (f c))).congr_deriv (by ring)
  obtain ⟨η, hη, hη_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hh0 hGc hGd
    (fun t => t ^ 3) (fun t => 3 * t ^ 2) (continuous_pow 3).continuousOn
    (fun t _ => by simpa using hasDerivAt_pow 3 t)
  have hsub : ∀ y ∈ Icc (c - η) (c + η), y ∈ Ioo a b := fun y hy =>
    ⟨by linarith [hy.1, hη.2], by linarith [hy.2, hη.2]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := symmetric_second_difference (f := f) (c := c) hη.1
    (fun y hy => D1 y (hsub y hy)) (fun y hy => D2 y (hsub y hy))
  refine ⟨ξ, ⟨by linarith [hξ.1, hη.2], by linarith [hξ.2, hη.2]⟩, ?_⟩
  have hGh : F (c + h) - F (c - h) - 2 * h * f c = (∫ x in a..b, f x) - (b - a) * f c := by
    simp only [F]
    rw [← hb, ← ha, integral_interval_sub_left (hint.mono_set (uIcc_subset_uIcc hcmem (by
      rw [uIcc_of_le hab.le]; exact ⟨hab.le, le_rfl⟩)))
      (hint.mono_set (uIcc_subset_uIcc hcmem (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)))]
    simp only [hh]
    ring
  rw [← hGh, iteratedDeriv_succ, iteratedDeriv_one]
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.1.ne'
  simp only [add_zero, sub_zero, sub_self, mul_zero, zero_mul, zero_pow three_ne_zero] at hη_eq
  rw [hξ_eq] at hη_eq
  apply mul_right_cancel₀ hη2
  have hba : b - a = 2 * h := by simp only [hh]; ring
  rw [hba]
  linear_combination (-1 / 3 : ℝ) * hη_eq

namespace QuadratureRule

variable {a b : ℝ}

/-- **The midpoint rule.** For $a \le b$, the midpoint rule on $[a, b]$ is the quadrature rule with
the single node $\frac{a + b}{2}$ and the coefficient $b - a$: it approximates $\int_a^b f(x)\,dx$
by $(b - a) f\bigl(\frac{a + b}{2}\bigr)$.

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.1, (6.4), p. 102)][levy2021numerical],
for an interval $[a, b]$. -/
noncomputable def midpoint (hab : a ≤ b) : QuadratureRule a b 1 where
  node _ := (a + b) / 2
  node_mem _ := ⟨by linarith, by linarith⟩
  coeff _ := b - a

/-- **The value of the midpoint rule.** For $a \le b$ and every real function $f$, the midpoint
rule on $[a, b]$ gives $(b - a) f\bigl(\frac{a + b}{2}\bigr)$.

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.1, (6.4), p. 102)][levy2021numerical],
for an interval $[a, b]$. -/
@[simp]
theorem midpoint_eval (hab : a ≤ b) (f : ℝ → ℝ) :
    (midpoint hab).eval f = (b - a) * f ((a + b) / 2) := by
  simp [eval, midpoint]

/-- **The midpoint rule is exact for polynomials of degree at most one.** For $a < b$ and every real
polynomial $p$ of degree at most $1$, the midpoint rule on $[a, b]$ gives
$\int_a^b p(x)\,dx$ exactly.

Source: derived here: it is the case $f'' = 0$ of the error formula of [D. Levy,
*Introduction to Numerical Analysis* (§6.1, (6.6), p. 104)][levy2021numerical]. -/
theorem midpoint_exactUpTo_one (hab : a < b) :
    (midpoint hab.le).ExactUpTo (QuadratureWeight.one hab) 1 := by
  rw [exactUpTo_iff_moments]
  intro k hk
  rw [midpoint_eval, QuadratureWeight.weightedIntegral_eq_setIntegral _ _ (fun _ => 1)
    (fun _ => rfl)]
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  interval_cases k
  · simp
  · simp only [pow_one, integral_id]
    ring

end QuadratureRule

end MetaMathlibExt
