/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at `bc0a5a31aa07d127ead55e6848aa133300c4ce0a`.
Original formalization by EnayatUllah (@EnayatUllah); ported with permission.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Elementary logarithmic and exponential bounds

For small nonnegative `x`, the logarithm `log (1 - x)` is squeezed between
`-x - x ^ 2` and `-x`, and the exponential `exp (-x)` is bounded above by
`1 - x + x ^ 2`. The lower log bound is proved by monotonicity of
`t ↦ log (1 - t) + t + t ^ 2` on `[0, 1 / 2]`; the upper log bound is a
specialization of `Real.log_le_sub_one_of_pos`; the exponential bound is
proved by monotonicity of `t ↦ 1 - t + t ^ 2 - exp (-t)` on `[0, ∞)`,
using `Real.add_one_le_exp`.

For nonnegative `t`, `log (1 + t)` is at most `t - t ^ 2 / 2 + t ^ 3 / 3`
(`Real.log_one_add_le_cubic`): the difference has derivative `t ^ 3 / (1 + t) ≥ 0`.

For $x>1$, we also show $\log x < (x-x^{-1})/2$ using `Real.self_lt_sinh_iff`, and on
$[\ell, \infty)$ with $\ell > 0$ the logarithm is Lipschitz with constant $1/\ell$
(`Real.abs_log_sub_log_le`). For $A \ge 1$ and $L > 0$, the function $x \mapsto xL - A \log x$
is strictly increasing on $[A/L, \infty)$ (`Real.mul_sub_mul_log_lt_mul_sub_mul_log`).

## References

* The strict logarithmic bound strengthens the former private `log_le_half_sub_inv` in
  `MathlibExt.NumberTheory.PrimeCounting.SquarefreeTotient`.
-/

@[expose] public section

namespace Real

open Set

/-- **Linear upper bound for $\log(1 - x)$.** For every real number $x$ with $1 - x > 0$,
$\log(1 - x) \le -x$. -/
theorem log_one_sub_le_neg (x : ℝ) (h1x : (0 : ℝ) < 1 - x) :
    Real.log (1 - x) ≤ -x := by
  have h := Real.log_le_sub_one_of_pos h1x
  linarith

/-- **Quadratic lower bound for $\log(1 - x)$.** For every real number $x$ with $0 < x < 1/2$,
$-x - x^2 \le \log(1 - x)$. -/
theorem neg_add_sq_le_log_one_sub (x : ℝ) (hx0 : 0 < x) (hx : x < 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  have hD : Convex ℝ (Set.Icc (0 : ℝ) (1 / 2)) := convex_Icc 0 (1 / 2)
  have hcont : ContinuousOn (fun t => Real.log (1 - t) + t + t ^ 2)
      (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · apply ContinuousOn.log
        · apply Continuous.continuousOn
          exact continuous_const.sub continuous_id
        · intro t ht
          simp only [Set.mem_Icc] at ht
          have hne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
          exact hne
      · exact continuous_id.continuousOn
    · apply Continuous.continuousOn
      exact continuous_pow 2
  have hdiff : DifferentiableOn ℝ (fun t => Real.log (1 - t) + t + t ^ 2)
      (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    apply DifferentiableOn.add
    · apply DifferentiableOn.add
      · apply DifferentiableOn.log
        · apply Differentiable.differentiableOn
          exact Differentiable.sub (differentiable_const (1 : ℝ)) differentiable_id
        · intro t ht
          have hsub : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
          simp only [Set.mem_Icc] at hsub
          have hne : (1 : ℝ) - t ≠ 0 := by linarith [hsub.2]
          exact hne
      · exact differentiable_id.differentiableOn
    · apply Differentiable.differentiableOn
      exact differentiable_pow 2
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      0 ≤ deriv (fun t => Real.log (1 - t) + t + t ^ 2) t := by
    intro t ht
    have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      rwa [interior_Icc] at ht
    simp only [Set.mem_Ioo] at hmem
    obtain ⟨ht0, ht12⟩ := hmem
    have h1t : (0 : ℝ) < 1 - t := by linarith
    have hne : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t
    have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - t)) t :=
      hsub.log hne
    have hid : HasDerivAt (fun t : ℝ => t) (1 : ℝ) t := hasDerivAt_id t
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℝ) * t) t := by
      have h := hasDerivAt_pow 2 (t : ℝ)
      simpa using h
    have hfall : HasDerivAt (fun t => Real.log (1 - t) + t + t ^ 2)
        ((-1) / (1 - t) + 1 + (2 * t)) t :=
      (hlog.add hid).add hpow
    rw [hfall.deriv]
    have heq2 : (-1 : ℝ) / (1 - t) + 1 + (2 * t) = t * (1 - 2 * t) / (1 - t) := by
      field_simp
      ring
    rw [heq2]
    apply div_nonneg _ (le_of_lt h1t)
    have hnn0 : 0 ≤ t := le_of_lt ht0
    have hnn1 : 0 ≤ (1 : ℝ) - 2 * t := by linarith
    exact mul_nonneg hnn0 hnn1
  have hmono : MonotoneOn (fun t => Real.log (1 - t) + t + t ^ 2)
      (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg hD hcont hdiff hnonneg
  have hxmem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt hx0, le_of_lt hx⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hle : (0 : ℝ) ≤ Real.log (1 - x) + x + x ^ 2 := by
    have h := hmono h0mem hxmem hxmem.1
    simpa using h
  linarith

/-- **Two-sided bound for $\log(1 - x)$.** For every real number $x$ with $0 < x < 1/2$,
$-x - x^2 \le \log(1 - x) \le -x$. -/
theorem log_one_sub_bounds (x : ℝ) (hx0 : 0 < x) (hx : x < 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  exact ⟨neg_add_sq_le_log_one_sub x hx0 hx, log_one_sub_le_neg x h1x⟩

/-- **Cubic upper bound for $\log(1 + t)$.** For every real number $t \ge 0$,
$\log(1 + t) \le t - t^2/2 + t^3/3$. -/
theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hD (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivAt f (x ^ 3 / (1 + x)) x := by
    have hx' : 0 < (1 : ℝ) + x := add_pos_of_pos_of_nonneg one_pos hx
    have hlog := ((hasDerivAt_id x).const_add (1 : ℝ)).log (by simpa using hx'.ne')
    have hpoly := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    convert hpoly.sub hlog using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hx'.ne']
      ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by have hx0 : (0 : ℝ) ≤ x := interior_subset hx; positivity)
  have h := hmono (by norm_num : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp [f] at h
  norm_num at h
  linarith

/-- **Quadratic upper bound for $e^{-x}$.** For every real number $x \ge 0$,
$e^{-x} \le 1 - x + x^2$. -/
theorem exp_neg_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have hf_diff :
      Differentiable ℝ (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) := by
    fun_prop
  have hf_cont :
      ContinuousOn (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) (Set.Ici 0) :=
    hf_diff.continuous.continuousOn
  have hf'_diff :
      DifferentiableOn ℝ (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t))
        (interior (Set.Ici (0 : ℝ))) :=
    hf_diff.differentiableOn
  have hderiv : ∀ t : ℝ,
      deriv (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) t
        = -1 + 2 * t + Real.exp (-t) := by
    intro t
    have e1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have e2 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have e3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hfun : (id * id : ℝ → ℝ) = (fun t : ℝ => t ^ 2) := by
        funext x
        simp [Pi.mul_apply, id, pow_two]
      rw [hfun] at h
      have hval : (2 * t) = (1 * t + t * 1) := by ring
      rw [hval]
      exact h
    have e4 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
      simpa [Function.comp_def] using h
    have hcomb := ((e1.sub e2).add e3).sub e4
    have hval : (-1 + 2 * t + Real.exp (-t))
        = ((0 - 1) + 2 * t - -Real.exp (-t)) := by
      ring
    rw [hval]
    exact hcomb.deriv
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ deriv (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) t := by
    intro t ht
    rw [hderiv t]
    have hexp : 1 + (-t) ≤ Real.exp (-t) := by
      have h := Real.add_one_le_exp (-t)
      linarith
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    linarith
  have hmono : MonotoneOn (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t))
      (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont hf'_diff hnonneg
  have hle : (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) 0
      ≤ (fun t : ℝ => 1 - t + t ^ 2 - Real.exp (-t)) x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [neg_zero, Real.exp_zero] at hle
  norm_num at hle
  linarith

/-- **Strict upper bound for the logarithm above one.** For every real $x>1$,
$\log x < (x-x^{-1})/2$. -/
theorem log_lt_half_sub_inv {x : ℝ} (hx : 1 < x) : log x < (x - x⁻¹) / 2 := by
  rw [← sinh_log (zero_lt_one.trans hx)]
  exact self_lt_sinh_iff.mpr (log_pos hx)

/-- **The logarithm is Lipschitz away from zero.** For real numbers `ℓ > 0`, `a ≥ ℓ` and
`b ≥ ℓ`, `|log a - log b| ≤ |a - b| / ℓ`.

Source: derived here (standard; from `log x ≤ x - 1`). -/
theorem abs_log_sub_log_le {a b ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ℓ ≤ a) (hb : ℓ ≤ b) :
    |log a - log b| ≤ |a - b| / ℓ := by
  have key : ∀ u v : ℝ, ℓ ≤ u → ℓ ≤ v → log v - log u ≤ |u - v| / ℓ := by
    intro u v hu hv
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    have h1 : log v - log u ≤ (v - u) / u := by
      rw [← log_div hv0.ne' hu0.ne', sub_div, div_self hu0.ne']
      exact log_le_sub_one_of_pos (div_pos hv0 hu0)
    have h2 : (v - u) / u ≤ |u - v| / ℓ := by
      calc (v - u) / u ≤ |u - v| / u := by
            gcongr; rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ |u - v| / ℓ := div_le_div_of_nonneg_left (abs_nonneg _) hℓ hu
    linarith
  rw [abs_le]
  constructor
  · have := key a b ha hb; linarith
  · have := key b a hb ha; rw [abs_sub_comm] at this; linarith

/-- **Monotonicity of `x ↦ x L - A log x`.** For real numbers `A ≥ 1` and `L > 0`, the function
`x ↦ x * L - A * log x` is strictly increasing on `[A / L, ∞)`: if `A / L ≤ x < x'` and `0 < x`,
then `x * L - A * log x < x' * L - A * log x'`.

Source: derived here, from `log y < y - 1` for `y = x' / x`. -/
theorem mul_sub_mul_log_lt_mul_sub_mul_log (A L x x' : ℝ) (hA1 : 1 ≤ A) (hL : 0 < L)
    (hdiv : A / L ≤ x) (hlt : x < x') (hxpos : 0 < x) :
    x * L - A * log x < x' * L - A * log x' := by
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
  have hx'pos : (0 : ℝ) < x' := lt_trans hxpos hlt
  have hstrict : log (x' / x) < (x' - x) / x := by
    have hgt : (1 : ℝ) < x' / x := by
      rw [lt_div_iff₀ hxpos]
      simpa using hlt
    have hne : x' / x ≠ 1 := ne_of_gt hgt
    have hle := log_lt_sub_one_of_pos (div_pos hx'pos hxpos) hne
    have heq : (x' - x) / x = x' / x - 1 := by
      rw [sub_div, div_self hxpos.ne']
    rw [heq]
    exact hle
  have hAmul : A * log (x' / x) < A * ((x' - x) / x) :=
    mul_lt_mul_of_pos_left hstrict hApos
  have hAx : A / x ≤ L := by
    have h2 : A ≤ x * L := by
      have hdiv' := hdiv
      rwa [div_le_iff₀ hL] at hdiv'
    rwa [div_le_iff₀ hxpos, mul_comm L x]
  have hfin : A * ((x' - x) / x) ≤ (x' - x) * L := by
    have hnn : (0 : ℝ) ≤ x' - x := sub_nonneg.mpr hlt.le
    calc A * ((x' - x) / x) = (x' - x) * (A / x) := by ring
      _ ≤ (x' - x) * L := mul_le_mul_of_nonneg_left hAx hnn
  have hchain : A * log (x' / x) < (x' - x) * L :=
    lt_of_lt_of_le hAmul hfin
  have hlogeq : log (x' / x) = log x' - log x :=
    log_div hx'pos.ne' hxpos.ne'
  have hpos : (0 : ℝ) < (x' - x) * L - A * (log x' - log x) := by
    rw [← hlogeq]
    exact sub_pos.mpr hchain
  have hdecomp : (x' - x) * L - A * (log x' - log x) =
      (x' * L - A * log x') - (x * L - A * log x) := by
    ring
  rw [hdecomp] at hpos
  exact sub_pos.mp hpos

end Real
