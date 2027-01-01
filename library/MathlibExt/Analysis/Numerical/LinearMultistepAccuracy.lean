/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistepOrderConditions
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

/-! # Uniform Taylor expansion of the exact multistep defect -/

@[expose] public section

open Finset Set

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ}

/-- A method has order at least `p` if its signed truncation error is uniformly `O(h^p)`
over the full mesh windows for every IVP in the consistency definition whose solution is
`C^(p+1)` on the closed interval. The constant and step limit may depend on the problem.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Definition 6 and Eq. (47). -/
def HasUniformOrderAtLeast (m : LinearMultistepData k) (hs : m.stencilWeightSum ≠ 0) (p : ℕ) :
    Prop :=
  ∀ (f : ℝ → ℝ → ℝ) (a b y₀ : ℝ), a < b →
    ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) →
    (∃ L : NNReal, ∀ x ∈ Icc a b, LipschitzWith L (f x)) →
    ∀ (y : ℝ → ℝ), y a = y₀ → IsIntegralCurveOn y f (Icc a b) →
      ContDiffOn ℝ (p + 1 : ℕ) y (Icc a b) →
      ∃ K : ℝ, ∃ h₀ > (0 : ℝ), ∀ h (hh : 0 < h), h ≤ h₀ → ∀ n : ℕ,
        a + ((n + k : ℕ) : ℝ) * h ≤ b → |m.truncationError hs y a b h hh n| ≤ K * h ^ p

/-- The order of accuracy is the greatest positive order for which the method-wide uniform
error bound holds. Exactness on a particular curve is not this property.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Definition 6, p. 27. -/
def HasAccuracyOrder (m : LinearMultistepData k) (hs : m.stencilWeightSum ≠ 0) (p : ℕ) : Prop :=
  1 ≤ p ∧ m.HasUniformOrderAtLeast hs p ∧ ∀ q > p, ¬m.HasUniformOrderAtLeast hs q

-- Use the Taylor polynomial on the original interval throughout. This proves the remainder
-- estimate uniformly in the center, including a center at a closed endpoint.
private theorem uniform_taylor {a b : ℝ} {f : ℝ → ℝ} {q : ℕ} (hab : a < b)
    (hf : ContDiffOn ℝ (q + 1 : ℕ) f (Icc a b)) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      |f v - taylorWithinEval f q (Icc a b) u v| ≤ C * (v - u) ^ (q + 1) := by
  have hu := uniqueDiffOn_Icc hab
  have hcont := hf.continuousOn_iteratedDerivWithin (m := q + 1) le_rfl hu
  have hdiff := hf.differentiableOn_iteratedDerivWithin (m := q)
    (by exact_mod_cast Nat.lt_succ_self q) hu
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.norm
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hfac : 0 < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  refine ⟨B / q.factorial, div_nonneg hB hfac.le, fun u hu₀ v hv huv => ?_⟩
  let g (t : ℝ) := taylorWithinEval f q (Icc a b) t v
  let g' (t : ℝ) := ((q.factorial : ℝ)⁻¹ * (v - t) ^ q) *
    iteratedDerivWithin (q + 1) f (Icc a b) t
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu₀.1 hv.2
  have hg (t : ℝ) (ht : t ∈ Icc u v) : HasDerivWithinAt g (g' t) (Icc u v) t := by
    have h := hasDerivWithinAt_taylorWithinEval_at_Icc v hab (hsub ht) hf.of_succ hdiff
    exact (by simpa only [g, g', smul_eq_mul] using h.mono hsub : _)
  have hb (t : ℝ) (ht : t ∈ Ico u v) :
      ‖g' t‖ ≤ (q.factorial : ℝ)⁻¹ * (v - u) ^ q * B := by
    have htv : 0 ≤ v - t := sub_nonneg.mpr ht.2.le
    have htB : |iteratedDerivWithin (q + 1) f (Icc a b) t| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (hM ⟨t, hsub (Ico_subset_Icc_self ht), rfl⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs]
    simp only [g', abs_mul, abs_inv, abs_of_pos hfac, abs_pow, abs_of_nonneg htv]
    have hp : (v - t) ^ q ≤ (v - u) ^ q := pow_le_pow_left₀ htv (sub_le_sub_left ht.1 v) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hfac.le)) htB
      (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hfac.le) (pow_nonneg (sub_nonneg.mpr huv) _))
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hg hb v (right_mem_Icc.mpr huv)
  dsimp only [g] at H
  rw [taylorWithinEval_self, Real.norm_eq_abs] at H
  refine H.trans_eq ?_
  rw [pow_succ, div_eq_mul_inv]
  ring

private theorem taylor_eq_jet (y : ℝ → ℝ) (q : ℕ) (D : Set ℝ) (x t : ℝ) :
    taylorWithinEval y q D x t =
      ∑ r ∈ range (q + 1), iteratedDerivWithin r y D x * (t - x) ^ r / r.factorial := by
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro r _
  rw [smul_eq_mul, div_eq_mul_inv]
  ring

/-- With `p+2` continuous derivatives, the defect has a uniform Taylor expansion through
degree `p+1`, with raw remainder bounded by `K h^(p+2)` over the full windows. All
sampled derivatives are within the closed solution interval.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, expansion (47).

Derived here with a uniform remainder estimate on the original interval. -/
theorem rawDefect_uniform_expansion (m : LinearMultistepData k) (p : ℕ)
    {a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hy : ContDiffOn ℝ (p + 2 : ℕ) y (Icc a b)) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ Icc a b, ∀ h ≥ (0 : ℝ), x + (k : ℝ) * h ≤ b →
      |m.rawDefect y (derivWithin y (Icc a b)) x h -
        ∑ q ∈ range (p + 2), m.errorCoefficient q * h ^ q *
          iteratedDerivWithin q y (Icc a b) x| ≤ K * h ^ (p + 2) := by
  let D := Icc a b
  let y' := derivWithin y D
  have hy' : ContDiffOn ℝ (p + 1 : ℕ) y' D :=
    hy.derivWithin (uniqueDiffOn_Icc hab) (by exact_mod_cast Nat.le_refl (p + 2))
  obtain ⟨C, hC, hTy⟩ := uniform_taylor (q := p + 1) hab hy
  obtain ⟨E, hE, hTd⟩ := uniform_taylor (q := p) hab hy'
  let A (j : Fin (k + 1)) := m.rho.coeff j.val
  let B (j : Fin (k + 1)) := m.sigma.coeff j.val
  let K j := |A j| * C * (j.val : ℝ) ^ (p + 2) + |B j| * E * (j.val : ℝ) ^ (p + 1)
  have hK : ∀ j : Fin (k + 1), 0 ≤ K j := by intro j; dsimp [K]; positivity
  refine ⟨∑ j, K j, sum_nonneg (fun j _ => hK j), fun x hx h hh hb => ?_⟩
  let t (j : Fin (k + 1)) := x + (j.val : ℝ) * h
  let Y := taylorWithinEval y (p + 1) D x
  let V := taylorWithinEval y' p D x
  have htime (j : Fin (k + 1)) : x ≤ t j ∧ t j ∈ D := by
    have hleft : x ≤ t j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
    have hj : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨hleft, hx.1.trans hleft, (add_le_add le_rfl (mul_le_mul_of_nonneg_right hj hh)).trans hb⟩
  have hpoly : m.rawDefect Y V x h =
      ∑ q ∈ range (p + 2), m.errorCoefficient q * h ^ q * iteratedDerivWithin q y D x := by
    have hY : Y = fun t => ∑ q ∈ range (p + 2), iteratedDerivWithin q y D x *
        (t - x) ^ q / q.factorial := funext (taylor_eq_jet y (p + 1) D x)
    have hV : V = fun t => ∑ q ∈ range (p + 1), iteratedDerivWithin (q + 1) y D x *
        (t - x) ^ q / q.factorial := by
      funext t
      dsimp only [V]
      rw [taylor_eq_jet]
      simp only [iteratedDerivWithin_succ', y']
    rw [hY, hV, rawDefect_jet]
  rw [← hpoly]
  have he : m.rawDefect y y' x h - m.rawDefect Y V x h =
      ∑ j, (A j * (y (t j) - Y (t j)) - h * B j * (y' (t j) - V (t j))) := by
    simp only [rawDefect, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    change (A j * y (t j) - h * B j * y' (t j)) - (A j * Y (t j) - h * B j * V (t j)) = _
    ring
  change |m.rawDefect y y' x h - m.rawDefect Y V x h| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h₁ := hTy x hx (t j) (htime j).2 (htime j).1
  have h₂ := hTd x hx (t j) (htime j).2 (htime j).1
  have off : t j - x = (j.val : ℝ) * h := add_sub_cancel_left x _
  rw [off, mul_pow] at h₁ h₂
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hh]
  calc
    _ ≤ |A j| * (C * ((j.val : ℝ) ^ (p + 2) * h ^ (p + 2))) +
        h * |B j| * (E * ((j.val : ℝ) ^ (p + 1) * h ^ (p + 1))) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hh (abs_nonneg _)))
    _ = _ := by
      dsimp only [K]
      rw [show h ^ (p + 2) = h ^ (p + 1) * h from pow_succ _ _]
      ring

/-- Equation (46) expressed using the raw stencil evaluated at the mesh base point. The
identity uses closed-interval derivatives and does not need a differential equation witness.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (46). -/
theorem truncationError_eq_rawDefect_derivWithin (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) (y : ℝ → ℝ) (a b h : ℝ) (hh : 0 < h) (n : ℕ) :
    m.truncationError hs y a b h hh n =
      m.rawDefect y (derivWithin y (Icc a b)) (a + (n : ℝ) * h) h /
        (h * m.stencilWeightSum) := by
  dsimp only [truncationError, rawDefect]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add, add_mul, add_assoc]

/-- After normalization, the Taylor remainder through degree `p+1` is uniformly bounded
by `K h^(p+1)` for every positive step and every full window. The displayed Taylor sum
itself is divided by the same signed denominator as the defect.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (47) and the leading-term formula after Definition 6.

Derived here by normalizing the uniform raw remainder. -/
theorem truncationError_uniform_expansion (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) (p : ℕ) {a b : ℝ} {y : ℝ → ℝ} (hab : a < b)
    (hy : ContDiffOn ℝ (p + 2 : ℕ) y (Icc a b)) :
    ∃ K ≥ (0 : ℝ), ∀ h (hh : 0 < h) (n : ℕ), a + ((n + k : ℕ) : ℝ) * h ≤ b →
      |m.truncationError hs y a b h hh n -
        (∑ q ∈ range (p + 2), m.errorCoefficient q * h ^ q *
          iteratedDerivWithin q y (Icc a b) (a + (n : ℝ) * h)) / (h * m.stencilWeightSum)| ≤
        K * h ^ (p + 1) := by
  obtain ⟨C, hC, hb⟩ := rawDefect_uniform_expansion m p hab hy
  have hσ : 0 < |m.stencilWeightSum| := abs_pos.mpr hs
  refine ⟨C / |m.stencilWeightSum|, div_nonneg hC hσ.le, fun h hh n hwin => ?_⟩
  let x := a + (n : ℝ) * h
  have hxk : x + (k : ℝ) * h ≤ b := by
    simpa only [x, Nat.cast_add, add_mul, add_assoc] using hwin
  have hx : x ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le),
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh.le)).trans hxk⟩
  rw [truncationError_eq_rawDefect_derivWithin, ← sub_div, abs_div, abs_mul, abs_of_pos hh]
  apply (div_le_iff₀ (mul_pos hh hσ)).mpr
  refine (hb x hx h hh.le hxk).trans_eq ?_
  rw [show h ^ (p + 2) = h ^ (p + 1) * h from pow_succ _ _]
  field_simp [hσ.ne']

/-- If the coefficients through degree `p` vanish and `p ≥ 1`, all `C^(p+1)` solutions
satisfy the order-at-least-`p` mesh bound. No global differentiability off the interval is used.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (47), Definition 6 and its characterization. -/
theorem hasUniformOrderAtLeast_of_coefficients (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) {p : ℕ} (hp : 1 ≤ p)
    (hc : ∀ q ≤ p, m.errorCoefficient q = 0) : m.HasUniformOrderAtLeast hs p := by
  cases p with
  | zero => omega
  | succ p =>
    intro _ a b _ hab _ _ y _ _ hy
    obtain ⟨C, _, hb⟩ := truncationError_uniform_expansion m hs p hab hy
    refine ⟨C, 1, zero_lt_one, fun h hh _ n hn => ?_⟩
    have he : (∑ q ∈ range (p + 2), m.errorCoefficient q * h ^ q *
        iteratedDerivWithin q y (Icc a b) (a + (n : ℝ) * h)) = 0 := by
      apply sum_eq_zero
      intro q hq
      rw [hc q (Nat.le_of_lt_succ (mem_range.mp hq)), zero_mul, zero_mul]
    simpa only [he, zero_div, sub_zero] using hb h hh n hn

/-- With the first `p+1` coefficients zero and `C^(p+2)` data, the signed truncation error
has the leading term `C_(p+1) h^p y^(p+1)(x_n) / σ(1)`, uniformly in the mesh index.
The statement does not require that this leading coefficient be nonzero.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, leading-term formula after Definition 6, p. 27. -/
theorem truncationError_leading_term (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) (p : ℕ) (hc : ∀ q ≤ p, m.errorCoefficient q = 0)
    {a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hy : ContDiffOn ℝ (p + 2 : ℕ) y (Icc a b)) :
    ∃ K ≥ (0 : ℝ), ∀ h (hh : 0 < h) (n : ℕ), a + ((n + k : ℕ) : ℝ) * h ≤ b →
      |m.truncationError hs y a b h hh n -
        (m.errorCoefficient (p + 1) / m.stencilWeightSum) * h ^ p *
          iteratedDerivWithin (p + 1) y (Icc a b) (a + (n : ℝ) * h)| ≤ K * h ^ (p + 1) := by
  obtain ⟨C, hC, hb⟩ := truncationError_uniform_expansion m hs p hab hy
  refine ⟨C, hC, fun h hh n hn => ?_⟩
  have he : (∑ q ∈ range (p + 1), m.errorCoefficient q * h ^ q *
      iteratedDerivWithin q y (Icc a b) (a + (n : ℝ) * h)) = 0 := by
    apply sum_eq_zero
    intro q hq
    rw [hc q (Nat.le_of_lt_succ (mem_range.mp hq)), zero_mul, zero_mul]
  have H := hb h hh n hn
  rw [sum_range_succ, he, zero_add] at H
  have hx : (m.errorCoefficient (p + 1) * h ^ (p + 1) *
      iteratedDerivWithin (p + 1) y (Icc a b) (a + (n : ℝ) * h)) / (h * m.stencilWeightSum) =
      (m.errorCoefficient (p + 1) / m.stencilWeightSum) * h ^ p *
        iteratedDerivWithin (p + 1) y (Icc a b) (a + (n : ℝ) * h) := by
    rw [pow_succ]
    field_simp [hh.ne', hs]
  rwa [hx] at H

/-- An order-at-least-`p` bound forces every coefficient through degree `p` to vanish.
For the monomial of degree `q ≤ p`, the first window has an exact defect proportional to
`C_q h^q`. A nonzero coefficient contradicts the uniform bound at a sufficiently small
positive step, without assuming a Taylor series for general solutions.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Eq. (47) and the characterization after Definition 6.

Derived here from the exact monomial test, including the constant test at `q=0`. -/
theorem coefficients_zero_of_hasUniformOrderAtLeast (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) {p : ℕ} (hp : m.HasUniformOrderAtLeast hs p) :
    ∀ q ≤ p, m.errorCoefficient q = 0 := by
  intro q hqp
  by_contra hz
  let y (x : ℝ) := x ^ q
  let f (x : ℝ) (_ : ℝ) := (q : ℝ) * x ^ (q - 1)
  have hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (continuous_const.mul (continuous_fst.pow _)).continuousOn
  have hcurve : IsIntegralCurveOn y f (Icc 0 1) :=
    fun t _ => (hasDerivAt_pow q t).hasDerivWithinAt
  have hid : ContDiff ℝ (p + 1 : ℕ) (fun x : ℝ => x) := contDiff_id
  have hy : ContDiffOn ℝ (p + 1 : ℕ) y (Icc 0 1) := (hid.pow q).contDiffOn
  obtain ⟨K, h₀, hh₀, hb⟩ := hp f 0 1 (y 0) zero_lt_one hf
    ⟨0, fun _ _ => LipschitzWith.const _⟩ y rfl hcurve hy
  let F := (q.factorial : ℝ) * m.errorCoefficient q
  let L := max K 0 * |m.stencilWeightSum|
  have hF : 0 < |F| := abs_pos.mpr (mul_ne_zero
    (by exact_mod_cast Nat.factorial_ne_zero q) hz)
  have hL : 0 ≤ L := mul_nonneg (le_max_right _ _) (abs_nonneg _)
  have hσ : 0 < |m.stencilWeightSum| := abs_pos.mpr hs
  let h := min (min h₀ (1 / ((k : ℝ) + 1))) (|F| / (2 * (L + 1)))
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hLp : 0 < 2 * (L + 1) := by linarith
  have hh : 0 < h := lt_min (lt_min hh₀ (div_pos zero_lt_one hk)) (div_pos hF hLp)
  have hh' : h ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hfit := (le_div_iff₀ hk).mp
    ((min_le_left (min h₀ (1 / ((k : ℝ) + 1))) (|F| / (2 * (L + 1)))).trans (min_le_right _ _))
  change h * ((k : ℝ) + 1) ≤ 1 at hfit
  have hkle : (k : ℝ) * h ≤ 1 := by nlinarith only [hh, hfit]
  have hle : h ≤ 1 := by nlinarith only [hfit, mul_nonneg (Nat.cast_nonneg k) hh.le]
  have hsmall' : h ≤ |F| / (2 * (L + 1)) := min_le_right _ _
  have hsmall : h * (2 * (L + 1)) ≤ |F| := (le_div_iff₀ hLp).mp hsmall'
  have hwin : (0 : ℝ) + ((0 + k : ℕ) : ℝ) * h ≤ 1 := by simpa using hkle
  have H := hb h hh hh' 0 hwin
  rw [truncationError_eq_rawDefect hs zero_lt_one hh hcurve 0 hwin] at H
  simp only [Nat.cast_zero, zero_mul, add_zero] at H
  change |m.rawDefect (fun t => t ^ q) (fun t => (q : ℝ) * t ^ (q - 1)) 0 h /
    (h * m.stencilWeightSum)| ≤ K * h ^ p at H
  rw [rawDefect_monomial] at H
  have he : (q.factorial : ℝ) * h ^ q * m.errorCoefficient q = h ^ q * F := by dsimp [F]; ring
  rw [he, abs_div, abs_mul (h ^ q) F, abs_mul h, abs_of_pos hh,
    abs_of_nonneg (pow_nonneg hh.le _)] at H
  have hmul := (div_le_iff₀ (mul_pos hh hσ)).mp H
  have hr : h ^ q * |F| ≤ L * h ^ (p + 1) := by
    calc
      _ ≤ (K * h ^ p) * (h * |m.stencilWeightSum|) := hmul
      _ ≤ (max K 0 * h ^ p) * (h * |m.stencilWeightSum|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg hh.le _)) (mul_nonneg hh.le hσ.le)
      _ = _ := by dsimp [L]; rw [pow_succ]; ring
  have hcancel : |F| ≤ L * h ^ (p + 1 - q) := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos hh q)).mp
    calc
      h ^ q * |F| ≤ L * h ^ (p + 1) := hr
      _ = h ^ q * (L * h ^ (p + 1 - q)) := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : q ≤ p + 1)]
  have hpow : h ^ (p + 1 - q) ≤ h := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p + 1 - q ≠ 0)
    rw [hr, pow_succ]
    exact mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le hle)
  have hlast := hcancel.trans (mul_le_mul_of_nonneg_left hpow hL)
  nlinarith only [hsmall, hlast, hh, mul_nonneg hL hh.le]

/-- For `p ≥ 1`, order at least `p` is equivalent to `C₀=⋯=C_p=0`.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, characterization after Definition 6. -/
theorem hasUniformOrderAtLeast_iff_coefficients (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    m.HasUniformOrderAtLeast hs p ↔ ∀ q ≤ p, m.errorCoefficient q = 0 :=
  ⟨coefficients_zero_of_hasUniformOrderAtLeast m hs, hasUniformOrderAtLeast_of_coefficients m hs hp⟩

/-- **Order conditions.** Exact order `p ≥ 1` is equivalent to vanishing through degree `p`
and a nonzero coefficient of degree `p+1`. Together with `truncationError_leading_term`,
this gives the error constant and its normalized leading term.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Definition 6 and its characterization, p. 27. -/
theorem hasAccuracyOrder_iff (m : LinearMultistepData k) (hs : m.stencilWeightSum ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) : m.HasAccuracyOrder hs p ↔
      (∀ q ≤ p, m.errorCoefficient q = 0) ∧ m.errorCoefficient (p + 1) ≠ 0 := by
  constructor
  · rintro ⟨_, h, hmax⟩
    have hc := (hasUniformOrderAtLeast_iff_coefficients m hs hp).mp h
    refine ⟨hc, fun hz => hmax (p + 1) (by omega) ?_⟩
    apply hasUniformOrderAtLeast_of_coefficients m hs (by omega)
    intro q hq
    by_cases hl : q ≤ p
    · exact hc q hl
    · rwa [show q = p + 1 by omega]
  · rintro ⟨hc, hz⟩
    refine ⟨hp, hasUniformOrderAtLeast_of_coefficients m hs hp hc, fun q hq h => ?_⟩
    exact hz (coefficients_zero_of_hasUniformOrderAtLeast m hs h (p + 1) (by omega))

end MathlibExt.Analysis.Numerical.LinearMultistepData
