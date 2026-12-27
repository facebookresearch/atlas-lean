/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.VanDerCorput.HigherDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Van der Corput oscillatory integral lemma

Stein treats smooth phases. Here the first derivative estimate works at class C¹,
so induction only requires Cᵏ regularity on the original closed interval. We weaken
the first-order constant from two to three to recover the specified recurrence.
Integration by parts against the primitive based at the left endpoint gives the
complex amplitude estimate.

## References

* [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and
  Oscillatory Integrals* (Chapter VIII, §1.2, pp. 332–334, Proposition 2 and
  Corollary)][stein1993harmonic].
-/

public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace VanDerCorput

/-- Suppose `a < b`, `f` is continuous on `[a, b]`, and its primitive based at `a`
has norm at most `M` throughout the interval. For a complex C¹ amplitude `ψ`, the
integral of `f * ψ` then has norm at most `M` times the sum of the right endpoint norm
and the integral of the norm of the interval derivative. Derived here by parts. -/
theorem amplitude {a b M : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b))
    (hM : ∀ y ∈ Icc a b, ‖∫ x in a..y, f x‖ ≤ M)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ 1 ψ (Icc a b)) :
    ‖∫ x in a..b, f x * ψ x‖ ≤ M * (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Icc a b) x‖) := by
  let P := fun y => ∫ x in a..y, f x
  let v := derivWithin ψ (Icc a b)
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hv : ContinuousOn v (Icc a b) := hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hvi : IntervalIntegrable v volume a b := hv.intervalIntegrable_of_Icc hab.le
  have hψc : ContinuousOn ψ [[a, b]] := by
    rw [uIcc_of_le hab.le]
    exact hψ.continuousOn
  have hPc : ContinuousOn P [[a, b]] :=
    continuousOn_primitive_interval' hi left_mem_uIcc
  have hψ' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt ψ (v x) x := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
    intro x hx
    exact (hψ.differentiableOn one_ne_zero x (mem_Icc_of_Ioo hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hP' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt P (f x) x := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
    intro x hx
    exact integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hip := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hψc hPc hψ' hP' hvi hi
  have hz : P a = 0 := by simp [P]
  rw [hz, mul_zero, sub_zero] at hip
  have htail : ‖∫ x in a..b, v x * P x‖ ≤ M * ∫ x in a..b, ‖v x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_ (hvi.norm.const_mul M)
    filter_upwards with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x (mem_Icc_of_Ioc hx)) (norm_nonneg _)
  calc
    _ = ‖∫ x in a..b, ψ x * f x‖ := by
      exact congrArg norm (integral_congr fun x _ => mul_comm _ _)
    _ = ‖ψ b * P b - ∫ x in a..b, v x * P x‖ := congrArg norm hip
    _ ≤ ‖ψ b * P b‖ + ‖∫ x in a..b, v x * P x‖ := norm_sub_le _ _
    _ ≤ M * ‖ψ b‖ + M * ∫ x in a..b, ‖v x‖ := by
      rw [norm_mul, mul_comm ‖ψ b‖]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hM b (right_mem_Icc.mpr hab.le)) (norm_nonneg _)) htail
    _ = _ := (mul_add _ _ _).symm

/-- Scale the given interval derivatives, retaining a single original interval for
all derivatives, including those evaluated at a new endpoint. -/
private lemma scaled_chain {a b : ℝ} (hab : a < b) {k : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ k φ (Icc a b)) (lam : ℝ) :
    Chain (fun i x => lam * iteratedDerivWithin i φ (Icc a b) x) k a b := by
  have hu := uniqueDiffOn_Icc hab
  constructor
  · intro i hi
    exact continuousOn_const.mul
      (hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hu)
  · intro i hi x hx
    have hd := hφ.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi) hu
    rw [iteratedDerivWithin_succ]
    exact ((hd x (mem_Icc_of_Ioo hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).const_mul lam

/-- The real scale which normalizes the oscillation parameter. -/
private lemma scale_pow {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    (lam ^ (-1 / (k : ℝ))) ^ k = lam⁻¹ := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.ne_zero_of_lt hk)
  rw [← Real.rpow_mul_natCast hl.le, div_mul_cancel₀ _ hk', Real.rpow_neg_one]

/-- On `[a, b]` with `a < b`, let a Cᵏ phase have an interval derivative of order
`k ≥ 1` of absolute value at least one. Require monotonicity in either direction of
the first derivative when `k = 1`. For every positive frequency, the same van der
Corput bound holds on every initial interval, derived here using the original derivative
data. When the initial interval is a singleton, the integral vanishes. -/
theorem primitive_bound {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ k φ (Icc a b))
    (hφk : ∀ x ∈ Icc a b, 1 ≤ |iteratedDerivWithin k φ (Icc a b) x|)
    (hmono : k = 1 → MonotoneOn (derivWithin φ (Icc a b)) (Icc a b) ∨
      AntitoneOn (derivWithin φ (Icc a b)) (Icc a b))
    (lam : ℝ) (hl : 0 < lam) :
    ∀ y ∈ Icc a b, ‖∫ x in a..y, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
      factor k * lam ^ (-1 / (k : ℝ)) := by
  let t := lam ^ (-1 / (k : ℝ))
  let F := fun i x => lam * iteratedDerivWithin i φ (Icc a b) x
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have h : Chain F k a b := scaled_chain hab hφ lam
  have hlow (x) (hx : x ∈ Icc a b) : 1 ≤ t ^ k * |F k x| := by
    unfold F t
    rw [scale_pow hl hk, abs_mul, abs_of_pos hl, ← mul_assoc,
      inv_mul_cancel₀ hl.ne', one_mul]
    exact hφk x hx
  intro y hy
  have hs := Icc_subset_Icc (le_refl a) hy.2
  have hm (he : k = 1) : MonotoneOn (F 1) (Icc a y) ∨ AntitoneOn (F 1) (Icc a y) := by
    unfold F
    rw [iteratedDerivWithin_one]
    rcases hmono he with hm | hm
    · exact Or.inl fun _ hx _ hz h => mul_le_mul_of_nonneg_left (hm (hs hx) (hs hz) h) hl.le
    · exact Or.inr fun _ hx _ hz h => mul_le_mul_of_nonneg_left (hm (hs hx) (hs hz) h) hl.le
  have he := scaled_bound hk ht hy.1 (h.restrict le_rfl le_rfl hy.2)
    (fun x hx => hlow x (hs (mem_Icc_of_Ioo hx))) hm
  simpa only [wave, F, iteratedDerivWithin_zero, t] using he

end VanDerCorput

namespace WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

open VanDerCorput

/-- **Van der Corput oscillatory integral lemma.** Let `a < b` and `k ≥ 1`. Suppose
`φ ∈ C^k([a, b]; ℝ)` with `|φ^{(k)}(x)| ≥ 1` on `[a, b]`, where `φ'` is
monotone (in either direction) when `k = 1`. Then there is a constant
`c > 0` depending only on `k`, namely `c = 5 * 2 ^ (k - 1) - 2`, such
that for every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x)‖ ≤ c * lam ^ (-1 / k)`, and moreover for
every amplitude `ψ ∈ C^1([a, b]; ℂ)` and every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x) * ψ x‖ ≤ c * lam ^ (-1 / k) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`.

All derivatives are interval derivatives on `Set.Icc a b`: `φ^{(k)}` is
`iteratedDerivWithin`, while `φ'` and `ψ'` are `derivWithin`. The constant is
chosen before `a`, `b`, `φ` and `lam`, so it is independent of them. No
integrability hypothesis is needed: the integrands are continuous on `[a, b]`
since `φ` and `ψ` are continuously differentiable there.

Source: [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality,
and Oscillatory Integrals* (Ch. VIII, §1.2, Proposition 2 and Corollary,
pp. 332–334)][stein1993harmonic] gives the classical estimates for smooth phases.
Here we prove the estimates for `C^k` phases on the closed interval and derive
the explicit constant `5 * 2 ^ (k - 1) - 2`. -/
theorem van_der_corput_oscillatory_integral
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c = 5 * (2 : ℝ) ^ (k - 1) - 2 ∧
      ∀ (a b : ℝ) (_hab : a < b) (φ : ℝ → ℝ)
      (_hφ : ContDiffOn ℝ k φ (Set.Icc a b))
      (_hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin k φ (Set.Icc a b) x|)
      (_hmono : k = 1 → MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
        AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b)),
      (∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
          c * lam ^ (-1 / (k : ℝ))) ∧
      (∀ (ψ : ℝ → ℂ), ContDiffOn ℝ 1 ψ (Set.Icc a b) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) * ψ x‖ ≤
          c * lam ^ (-1 / (k : ℝ)) *
            (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖)) := by
  refine ⟨factor k, factor_pos k, rfl, ?_⟩
  intro a b hab φ hφ hφk hmono
  have h := primitive_bound hk hab hφ hφk hmono
  constructor
  · exact fun lam hl => h lam hl b (right_mem_Icc.mpr hab.le)
  · intro ψ hψ lam hl
    have hc : ContinuousOn (fun x => lam * φ x) (Set.Icc a b) :=
      continuousOn_const.mul hφ.continuousOn
    exact amplitude hab (wave_continuousOn hc) (h lam hl) hψ

end WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted
