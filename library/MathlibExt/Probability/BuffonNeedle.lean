/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Buffon's needle: how often a short needle crosses one of the parallel lines

A floor is ruled by parallel lines at distance $d$ apart, and a needle of length $\ell$ falls on it
at random; the needle is short: $0 < \ell \le d$. How often does it cross a line? The distance of
the centre of the needle to the nearest line is uniform on $[0, d/2]$, the acute angle of the needle
to the lines is uniform on $[0, \pi/2]$, and the two are independent. With the distance $x$ and the
angle $\theta$, the needle crosses a line, touching included, exactly when
$x \le (\ell/2) \sin\theta$. It does so with probability $2\ell/(\pi d)$, the same as for a strict
crossing $x < (\ell/2) \sin\theta$.

* `crossing_probability`: for $0 < \ell \le d$, a centre at a uniform distance in $[0, d/2]$ and an
  independent uniform angle in $[0, \pi/2]$, the needle crosses a line with probability
  $2\ell/(\pi d)$, with or without touching.

**Reading.** A needle as long as the spacing crosses a line with probability $2/\pi$, between
$0.636$ and $0.637$, and a needle of half that length with probability $1/\pi$ (tests).

## References

* G.-L. Leclerc, comte de Buffon, *Essai d'arithmétique morale*, Supplément à l'Histoire naturelle 4
  (1777).
-/

@[expose] public section

namespace MathlibExt.Probability.BuffonNeedle

open MeasureTheory ProbabilityTheory Real Set

-- The uniform law on `[0, π/2]` integrates `(ℓ/d) sin θ` to `2ℓ/(πd)`.
private lemma lintegral_cond_sin {ℓ d : ℝ} (hℓ : 0 ≤ ℓ) (hd : 0 < d) (g : ℝ → ENNReal)
    (hg : EqOn g (fun θ => ENNReal.ofReal (ℓ / d * sin θ)) (Icc 0 (π / 2))) :
    ∫⁻ θ, g θ ∂(volume[|Icc (0 : ℝ) (π / 2)]) = ENNReal.ofReal (2 * ℓ / (π * d)) := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, setLIntegral_congr_fun measurableSet_Icc hg]
  have hint : IntegrableOn (fun θ => ℓ / d * sin θ) (Icc 0 (π / 2)) :=
    (continuous_const.mul continuous_sin).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (π / 2))] fun θ => ℓ / d * sin θ := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
    exact mul_nonneg (div_nonneg hℓ hd.le)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
    integral_sin, cos_zero, cos_pi_div_two, Real.volume_Icc, sub_zero, sub_zero, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by positivity), smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

-- The uniform law on `[0, d/2]` gives `{x ≤ c}` and `{x < c}` the measure `2c/d`, for
-- `0 ≤ c ≤ d/2`.
private lemma cond_Icc_apply {d c : ℝ} (hd : 0 < d) (hcd : c ≤ d / 2) :
    volume[Iic c | Icc (0 : ℝ) (d / 2)] = ENNReal.ofReal (2 * c / d) ∧
      volume[Iio c | Icc (0 : ℝ) (d / 2)] = ENNReal.ofReal (2 * c / d) := by
  have h1 : Icc (0 : ℝ) (d / 2) ∩ Iic c = Icc 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h0, -⟩, hx⟩
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨⟨h0, hx.trans hcd⟩, hx⟩
  have h2 : Icc (0 : ℝ) (d / 2) ∩ Iio c = Ico 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨⟨h0, -⟩, hx⟩
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨⟨h0, hx.le.trans hcd⟩, hx⟩
  have e : (ENNReal.ofReal (d / 2 - 0))⁻¹ * ENNReal.ofReal (c - 0) =
      ENNReal.ofReal (2 * c / d) := by
    rw [sub_zero, sub_zero, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine ⟨?_, ?_⟩
  · rw [cond_apply measurableSet_Icc, h1, Real.volume_Icc, Real.volume_Icc, e]
  · rw [cond_apply measurableSet_Icc, h2, Real.volume_Icc, Real.volume_Ico, e]

/-- **For $0 < \ell \le d$, a needle of length $\ell$ whose centre lies at a uniform distance in
$[0, d/2]$ from the nearest line and whose acute angle to the lines is uniform in $[0, \pi/2]$,
independently, crosses a line with probability $2\ell/(\pi d)$, with or without touching.** Let
$0 < \ell \le d$, and give the pairs $(x, \theta)$ the product of the uniform law on $[0, d/2]$ and
the uniform law on $[0, \pi/2]$. Then the set of pairs with $x \le (\ell/2) \sin\theta$ and the set
of pairs with $x < (\ell/2) \sin\theta$ both have the probability $2\ell/(\pi d)$.

Source: in substance, G.-L. Leclerc, comte de Buffon, *Essai d'arithmétique morale*, Supplément à
l'Histoire naturelle 4 (1777). Derived here: the statement in this form. -/
theorem crossing_probability {ℓ d : ℝ} (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) :
    ((volume[|Icc (0 : ℝ) (d / 2)]).prod (volume[|Icc (0 : ℝ) (π / 2)])).real
        {p | p.1 ≤ ℓ / 2 * sin p.2} = 2 * ℓ / (π * d) ∧
    ((volume[|Icc (0 : ℝ) (d / 2)]).prod (volume[|Icc (0 : ℝ) (π / 2)])).real
        {p | p.1 < ℓ / 2 * sin p.2} = 2 * ℓ / (π * d) := by
  have hd : 0 < d := hℓ.trans_le hℓd
  have hc : ∀ θ ∈ Icc (0 : ℝ) (π / 2), 0 ≤ ℓ / 2 * sin θ ∧ ℓ / 2 * sin θ ≤ d / 2 := by
    intro θ hθ
    have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hs1 : sin θ ≤ 1 := sin_le_one θ
    constructor
    · positivity
    · nlinarith
  have hval : ∀ θ ∈ Icc (0 : ℝ) (π / 2), 2 * (ℓ / 2 * sin θ) / d = ℓ / d * sin θ := by
    intro θ _
    ring
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ ℓ / 2 * sin p.2} :=
    measurableSet_le measurable_fst (measurable_const.mul (measurable_sin.comp measurable_snd))
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < ℓ / 2 * sin p.2} :=
    measurableSet_lt measurable_fst (measurable_const.mul (measurable_sin.comp measurable_snd))
  have hpos : 0 ≤ 2 * ℓ / (π * d) := by positivity
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, Measure.prod_apply_symm hm1]
    rw [lintegral_cond_sin hℓ.le hd _ fun θ hθ => ?_, ENNReal.toReal_ofReal hpos]
    change volume[Iic (ℓ / 2 * sin θ) | Icc (0 : ℝ) (d / 2)] = _
    rw [(cond_Icc_apply hd (hc θ hθ).2).1, hval θ hθ]
  · rw [measureReal_def, Measure.prod_apply_symm hm2]
    rw [lintegral_cond_sin hℓ.le hd _ fun θ hθ => ?_, ENNReal.toReal_ofReal hpos]
    change volume[Iio (ℓ / 2 * sin θ) | Icc (0 : ℝ) (d / 2)] = _
    rw [(cond_Icc_apply hd (hc θ hθ).2).2, hval θ hθ]

end MathlibExt.Probability.BuffonNeedle
