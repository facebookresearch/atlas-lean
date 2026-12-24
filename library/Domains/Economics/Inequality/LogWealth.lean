/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Log wealth with idiosyncratic returns and random lifetimes

In the economy of Kasa and Lei, a unit measure of agents die at Poisson rate `δ > 0`, each one who
dies is replaced by a newborn with log wealth `x₀`, and while alive an agent's log wealth follows a
Brownian motion with drift `a₀` and volatility `b₀ > 0`. This file defines the quadratic
`Γ(s) = ½ b₀² s² - a₀ s - δ` and the stationary densities of log wealth: the probability densities
on `ℝ`, continuous, twice continuously differentiable away from `x₀` and with one-sided derivatives
at `x₀`, that solve the stationary forward equation `½ b₀² f'' - a₀ f' - δ f = 0` away from `x₀`
and whose derivative jumps by `-2δ / b₀²` at `x₀`, where newborns enter.

The stationary density is unique and double exponential. With `φ₁ > 0 > φ₂` the roots of `Γ`, it
is `c̄ e^{φ₁ (x - x₀)}` left of `x₀` and `c̄ e^{φ₂ (x - x₀)}` right of it, where
`c̄ = φ₁ φ₂ / (φ₂ - φ₁)`. The proof solves the forward equation on each side of `x₀` as a linear
equation with constant coefficients, discards the exponential that is not integrable there, and
finds the common value at `x₀` from continuity and total mass one.

## Main definitions

* `gamma`: the quadratic `Γ`.
* `stationary_density`: the stationary-density predicate, given with the equivalence that
  specifies it.

## Main results

* `exists_roots_and_stationary_density_iff`: `Γ` has one positive and one negative root, and the
  stationary densities are exactly the double exponential with these exponents.

## Implementation notes

The two definitions were wanted statements of this namespace. They keep their names, types and
docstrings, so the pages that link them stay linked; this is why `stationary_density` keeps an
underscore in its name. The positivity hypotheses of `stationary_density` belong to its
statement; the definition does not use them.

## References

* [K. Kasa and X. Lei, *Risk, uncertainty, and the dynamics of inequality* (Section 3; Section 4,
  equations (4.13)–(4.16) and Proposition 4.2)][kasa2017risk]
-/

@[expose] public section

namespace WantedExt.Economics.LogWealthWanted

open MeasureTheory

/-- For $\delta,a_0,b_0,s\in\mathbb R$, define
$\Gamma(s)=\tfrac12 b_0^2s^2-a_0s-\delta$.

Source: K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality" (2018),
§4, equation (4.16), p. 69. -/
noncomputable def gamma (δ a₀ b₀ s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * b₀ ^ 2 * s ^ 2 - a₀ * s - δ

/-- Let $\delta,a_0,b_0,x_0\in\mathbb R$ with $\delta>0$ and $b_0>0$.
The stationary-density predicate $P$ is specified by the following equivalence for every
$f:\mathbb R\to\mathbb R$. $P(f)$ holds if and only if $f$ is pointwise nonnegative,
Lebesgue-integrable with integral one, continuous on $\mathbb R$, and $C^2$ off $x_0$;
its finite left and right derivatives $d_-$ and $d_+$ at $x_0$ exist; and
$\tfrac12 b_0^2 f''(x)-a_0 f'(x)-\delta f(x)=0$ for every $x\ne x_0$, with
$\tfrac12 b_0^2(d_+-d_-)=-\delta$.

The one-sided derivatives are derivatives within the closed half-lines
$(-\infty,x_0]$ and $[x_0,\infty)$, respectively.

Source: K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality",
Journal of Monetary Economics 94 (2018), 60–78, typeset journal article,
§3, p. 63 (population and replacement), and §4, eqs. (4.13)–(4.16), pp. 68–69
(log-wealth dynamics, forward equation and characteristic polynomial).
The interface condition is the classical stationary restatement of the point source in
(4.14), not a separately displayed equation in the paper.
https://doi.org/10.1016/j.jmoneco.2017.11.008. -/
@[nolint defsWithUnderscore]
def stationary_density (δ a₀ b₀ x₀ : ℝ) (hδ : 0 < δ) (hb₀ : 0 < b₀) :
    {P : (ℝ → ℝ) → Prop // ∀ f : ℝ → ℝ, P f ↔
      (∀ x : ℝ, 0 ≤ f x) ∧
      Integrable f volume ∧
      (∫ x : ℝ, f x ∂volume) = 1 ∧
      Continuous f ∧
      ContDiffOn ℝ 2 f ({x₀}ᶜ : Set ℝ) ∧
      ∃ dLeft dRight : ℝ,
        HasDerivWithinAt f dLeft (Set.Iic x₀) x₀ ∧
        HasDerivWithinAt f dRight (Set.Ici x₀) x₀ ∧
        (∀ x : ℝ, x ≠ x₀ →
          (1 / 2 : ℝ) * b₀ ^ 2 * deriv (deriv f) x - a₀ * deriv f x - δ * f x = 0) ∧
        (1 / 2 : ℝ) * b₀ ^ 2 * (dRight - dLeft) = -δ} :=
  have _ := hδ
  have _ := hb₀
  ⟨_, fun _ => Iff.rfl⟩

end WantedExt.Economics.LogWealthWanted

namespace Domains.Economics.LogWealth

open Real Set Filter Topology MeasureTheory
open WantedExt.Economics.LogWealthWanted

-- On an open preconnected set where `f` is twice continuously differentiable and solves
-- `f'' - (φ₁ + φ₂) f' + φ₁ φ₂ f = 0` with `φ₁ ≠ φ₂`, `f` combines `e^{φ₁ (x - c)}` and
-- `e^{φ₂ (x - c)}`.
private theorem exists_eq_of_ode {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hU' : IsPreconnected U)
    {φ₁ φ₂ : ℝ} (hφ : φ₁ ≠ φ₂) (c : ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hode : ∀ x ∈ U, deriv (deriv f) x - (φ₁ + φ₂) * deriv f x + φ₁ * φ₂ * f x = 0) :
    ∃ A B : ℝ, ∀ x ∈ U, f x = A * exp (φ₁ * (x - c)) + B * exp (φ₂ * (x - c)) := by
  have hf1 : ∀ x ∈ U, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hf2 : ∀ x ∈ U, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hdf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  -- `(f' - φ₂ f) e^{-φ₁ (x - c)}` is constant on `U`.
  have hu : ∀ x ∈ U, HasDerivAt (fun x => (deriv f x - φ₂ * f x) * exp (-(φ₁ * (x - c)))) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun x => deriv f x - φ₂ * f x)
        (deriv (deriv f) x - φ₂ * deriv f x) x := (hf2 x hx).sub ((hf1 x hx).const_mul φ₂)
    have h2 : HasDerivAt (fun x => exp (-(φ₁ * (x - c))))
        (exp (-(φ₁ * (x - c))) * -(φ₁ * 1)) x :=
      (((hasDerivAt_id' x).sub_const c).const_mul φ₁).neg.exp
    convert h1.mul h2 using 1
    linear_combination (-exp (-(φ₁ * (x - c)))) * hode x hx
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hU'
    (fun x hx => (hu x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hu x hx).deriv)
  have hh : ∀ x ∈ U, deriv f x - φ₂ * f x = C * exp (φ₁ * (x - c)) := by
    intro x hx
    rw [← hC x hx, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- `f e^{-φ₂ (x - c)} - C / (φ₁ - φ₂) e^{(φ₁ - φ₂) (x - c)}` is constant on `U`.
  have hsub : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hφ
  have hv : ∀ x ∈ U, HasDerivAt (fun x => f x * exp (-(φ₂ * (x - c))) -
      C / (φ₁ - φ₂) * exp ((φ₁ - φ₂) * (x - c))) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun x => exp (-(φ₂ * (x - c))))
        (exp (-(φ₂ * (x - c))) * -(φ₂ * 1)) x :=
      (((hasDerivAt_id' x).sub_const c).const_mul φ₂).neg.exp
    have h2 : HasDerivAt (fun x => exp ((φ₁ - φ₂) * (x - c)))
        (exp ((φ₁ - φ₂) * (x - c)) * ((φ₁ - φ₂) * 1)) x :=
      (((hasDerivAt_id' x).sub_const c).const_mul (φ₁ - φ₂)).exp
    convert ((hf1 x hx).mul h1).sub (h2.const_mul (C / (φ₁ - φ₂))) using 1
    have he : exp ((φ₁ - φ₂) * (x - c)) = exp (φ₁ * (x - c)) * exp (-(φ₂ * (x - c))) := by
      rw [← exp_add]; ring_nf
    have hA : C / (φ₁ - φ₂) * (φ₁ - φ₂) = C := div_mul_cancel₀ C hsub
    rw [he]
    linear_combination (-exp (-(φ₂ * (x - c)))) * hh x hx +
      (exp (φ₁ * (x - c)) * exp (-(φ₂ * (x - c)))) * hA
  obtain ⟨D, hD⟩ := hU.exists_is_const_of_deriv_eq_zero hU'
    (fun x hx => (hv x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hv x hx).deriv)
  refine ⟨C / (φ₁ - φ₂), D, fun x hx => ?_⟩
  have hDx := hD x hx
  have h1 : exp (-(φ₂ * (x - c))) * exp (φ₂ * (x - c)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : exp ((φ₁ - φ₂) * (x - c)) * exp (φ₂ * (x - c)) = exp (φ₁ * (x - c)) := by
    rw [← exp_add]; ring_nf
  linear_combination exp (φ₂ * (x - c)) * hDx - f x * h1 + C / (φ₁ - φ₂) * h2

-- An integrable function cannot stay at least `ε > 0` in absolute value on a set of infinite
-- measure.
private theorem false_of_le_abs {f : ℝ → ℝ} (hf : Integrable f) {s : Set ℝ} (hs : volume s = ⊤)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ s, ε ≤ |f x|) : False := by
  have h1 := hf.measure_norm_ge_lt_top hε
  have h2 : volume s ≤ volume {x | ε ≤ ‖f x‖} :=
    measure_mono fun x hx => by simpa [Real.norm_eq_abs] using h x hx
  rw [hs, top_le_iff] at h2
  exact h1.ne h2

-- With `φ₂ < 0 < φ₁`, an integrable function equal to `A e^{φ₁ (x - c)} + B e^{φ₂ (x - c)}` on
-- `(c, ∞)` has `A = 0`.
private theorem eq_zero_of_integrable_Ioi {f : ℝ → ℝ} (hf : Integrable f) {c A B φ₁ φ₂ : ℝ}
    (hφ₁ : 0 < φ₁) (hφ₂ : φ₂ < 0)
    (h : ∀ x ∈ Ioi c, f x = A * exp (φ₁ * (x - c)) + B * exp (φ₂ * (x - c))) : A = 0 := by
  by_contra hA
  have hA' : 0 < |A| := abs_pos.mpr hA
  have hpos : 0 < φ₁ * |A| := mul_pos hφ₁ hA'
  refine false_of_le_abs hf (s := Ioi (c + |B| / (φ₁ * |A|))) volume_Ioi hA' fun x hx => ?_
  have hx₀ : c < x :=
    lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hpos.le)) hx
  have hx' : |B| < (x - c) * (φ₁ * |A|) := (div_lt_iff₀ hpos).mp (by linarith [mem_Ioi.mp hx])
  rw [h x hx₀]
  have e1 : φ₁ * (x - c) + 1 ≤ exp (φ₁ * (x - c)) := add_one_le_exp _
  have e2 : exp (φ₂ * (x - c)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have key := abs_sub_abs_le_abs_sub (A * exp (φ₁ * (x - c))) (-(B * exp (φ₂ * (x - c))))
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _),
    sub_neg_eq_add] at key
  have k1 : |A| * (φ₁ * (x - c) + 1) ≤ |A| * exp (φ₁ * (x - c)) :=
    mul_le_mul_of_nonneg_left e1 (abs_nonneg A)
  have k2 : |B| * exp (φ₂ * (x - c)) ≤ |B| := mul_le_of_le_one_right (abs_nonneg B) e2
  nlinarith

-- With `φ₂ < 0 < φ₁`, an integrable function equal to `A e^{φ₁ (x - c)} + B e^{φ₂ (x - c)}` on
-- `(-∞, c)` has `B = 0`.
private theorem eq_zero_of_integrable_Iio {f : ℝ → ℝ} (hf : Integrable f) {c A B φ₁ φ₂ : ℝ}
    (hφ₁ : 0 < φ₁) (hφ₂ : φ₂ < 0)
    (h : ∀ x ∈ Iio c, f x = A * exp (φ₁ * (x - c)) + B * exp (φ₂ * (x - c))) : B = 0 := by
  by_contra hB
  have hB' : 0 < |B| := abs_pos.mpr hB
  have hpos : 0 < -φ₂ * |B| := mul_pos (neg_pos.mpr hφ₂) hB'
  refine false_of_le_abs hf (s := Iio (c - |A| / (-φ₂ * |B|))) volume_Iio hB' fun x hx => ?_
  have hx₀ : x < c := lt_of_lt_of_le hx (sub_le_self _ (div_nonneg (abs_nonneg _) hpos.le))
  have hx' : |A| < (c - x) * (-φ₂ * |B|) := (div_lt_iff₀ hpos).mp (by linarith [mem_Iio.mp hx])
  rw [h x hx₀]
  have e2 : φ₂ * (x - c) + 1 ≤ exp (φ₂ * (x - c)) := add_one_le_exp _
  have e1 : exp (φ₁ * (x - c)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have key := abs_sub_abs_le_abs_sub (B * exp (φ₂ * (x - c))) (-(A * exp (φ₁ * (x - c))))
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _),
    sub_neg_eq_add, add_comm] at key
  have k1 : |B| * (φ₂ * (x - c) + 1) ≤ |B| * exp (φ₂ * (x - c)) :=
    mul_le_mul_of_nonneg_left e2 (abs_nonneg B)
  have k2 : |A| * exp (φ₁ * (x - c)) ≤ |A| := mul_le_of_le_one_right (abs_nonneg A) e1
  nlinarith

-- A function continuous at `c` that agrees on `(c, ∞)` with a function continuous at `c` agrees
-- with it at `c`.
private theorem eq_of_eqOn_Ioi {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : EqOn f g (Ioi c)) : f c = g c :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ hx => (h hx).symm))

-- A function continuous at `c` that agrees on `(-∞, c)` with a function continuous at `c` agrees
-- with it at `c`.
private theorem eq_of_eqOn_Iio {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : EqOn f g (Iio c)) : f c = g c :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ hx => (h hx).symm))

-- `K e^{φ (x - c)}` as a constant times `e^{φ x}`.
private theorem mul_exp_mul_sub (K φ c x : ℝ) :
    K * exp (φ * (x - c)) = K * exp (-(φ * c)) * exp (φ * x) := by
  rw [mul_assoc, ← exp_add]; ring_nf

-- The two-sided exponential with value `K` at `c` is integrable.
private theorem integrable_twoSided (K : ℝ) {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : φ₂ < 0) (c : ℝ) :
    Integrable fun x => if x ≤ c then K * exp (φ₁ * (x - c)) else K * exp (φ₂ * (x - c)) := by
  have hL : IntegrableOn
      (fun x => if x ≤ c then K * exp (φ₁ * (x - c)) else K * exp (φ₂ * (x - c))) (Iic c) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hφ₁ c).const_mul (K * exp (-(φ₁ * c))))
      (fun x hx => by rw [ite_eq_left (mem_Iic.mp hx), mul_exp_mul_sub]) measurableSet_Iic
  have hR : IntegrableOn
      (fun x => if x ≤ c then K * exp (φ₁ * (x - c)) else K * exp (φ₂ * (x - c))) (Ioi c) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi hφ₂ c).const_mul (K * exp (-(φ₂ * c))))
      (fun x hx => by rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hx)), mul_exp_mul_sub])
      measurableSet_Ioi
  simpa [Iic_union_Ioi, integrableOn_univ] using hL.union hR

-- The integral of the two-sided exponential with value `K` at `c`.
private theorem integral_twoSided (K : ℝ) {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : φ₂ < 0) (c : ℝ) :
    ∫ x, (if x ≤ c then K * exp (φ₁ * (x - c)) else K * exp (φ₂ * (x - c))) =
      K * (1 / φ₁ - 1 / φ₂) := by
  rw [← integral_add_compl measurableSet_Iic (integrable_twoSided K hφ₁ hφ₂ c), compl_Iic,
    setIntegral_congr_fun measurableSet_Iic (g := fun x => K * exp (-(φ₁ * c)) * exp (φ₁ * x))
      (fun x hx => by rw [ite_eq_left (mem_Iic.mp hx), mul_exp_mul_sub]),
    setIntegral_congr_fun measurableSet_Ioi (g := fun x => K * exp (-(φ₂ * c)) * exp (φ₂ * x))
      (fun x hx => by rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hx)), mul_exp_mul_sub]),
    integral_const_mul, integral_const_mul, integral_exp_mul_Iic hφ₁, integral_exp_mul_Ioi hφ₂,
    exp_neg, exp_neg]
  field_simp
  ring

-- The derivative of `K e^{φ (x - c)}`.
private theorem deriv_mul_exp (K φ c : ℝ) :
    deriv (fun x => K * exp (φ * (x - c))) = fun x => K * φ * exp (φ * (x - c)) := by
  funext y
  refine ((((hasDerivAt_id' y).sub_const c).const_mul φ).exp.const_mul K).deriv.trans ?_
  ring

/-- **The stationary log-wealth density is double exponential.** Let
$\delta,a_0,b_0,x_0\in\mathbb R$ with $\delta>0$ and $b_0>0$, and let
$\Gamma(s)=\tfrac12 b_0^2s^2-a_0s-\delta$. Then $\Gamma$ has a positive root $\varphi_1$ and a
negative root $\varphi_2$, which are its only roots,
$\bar c=\varphi_1\varphi_2/(\varphi_2-\varphi_1)$ is positive, and a function
$f:\mathbb R\to\mathbb R$ is a stationary density of log wealth if and only if
$f(x)=\bar c\,e^{\varphi_1(x-x_0)}$ for $x\le x_0$ and
$f(x)=\bar c\,e^{\varphi_2(x-x_0)}$ for $x>x_0$.

Kasa and Lei leave the two constants to continuity at $x_0$ and total mass one, and sketch a proof
by Laplace transforms; here the constant is explicit, and uniqueness is proved by solving the
equation on each side of $x_0$.

Source: [K. Kasa and X. Lei, *Risk, uncertainty, and the dynamics of inequality* (§4,
Proposition 4.2, (4.16) and (4.18))][kasa2017risk]. -/
theorem exists_roots_and_stationary_density_iff (δ a₀ b₀ x₀ : ℝ) (hδ : 0 < δ) (hb₀ : 0 < b₀) :
    ∃ φ₁ φ₂ : ℝ, 0 < φ₁ ∧ φ₂ < 0 ∧ gamma δ a₀ b₀ φ₁ = 0 ∧ gamma δ a₀ b₀ φ₂ = 0 ∧
      (∀ s, gamma δ a₀ b₀ s = 0 → s = φ₁ ∨ s = φ₂) ∧ 0 < φ₁ * φ₂ / (φ₂ - φ₁) ∧
      ∀ f : ℝ → ℝ, (stationary_density δ a₀ b₀ x₀ hδ hb₀).1 f ↔
        f = fun x => if x ≤ x₀ then φ₁ * φ₂ / (φ₂ - φ₁) * exp (φ₁ * (x - x₀))
          else φ₁ * φ₂ / (φ₂ - φ₁) * exp (φ₂ * (x - x₀)) := by
  -- The roots `(a₀ ± √(a₀² + 2 b₀² δ)) / b₀²`.
  set s := √(a₀ ^ 2 + 2 * b₀ ^ 2 * δ) with hs
  have hb2 : 0 < b₀ ^ 2 := by positivity
  have hs2 : s ^ 2 = a₀ ^ 2 + 2 * b₀ ^ 2 * δ := sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsa : a₀ < s := by nlinarith [mul_pos hb2 hδ]
  have hsa' : -a₀ < s := by nlinarith [mul_pos hb2 hδ]
  set φ₁ := (a₀ + s) / b₀ ^ 2 with hφ₁
  set φ₂ := (a₀ - s) / b₀ ^ 2 with hφ₂
  have h₁ : 0 < φ₁ := div_pos (by linarith) hb2
  have h₂ : φ₂ < 0 := div_neg_of_neg_of_pos (by linarith) hb2
  have hsum : φ₁ + φ₂ = 2 * a₀ / b₀ ^ 2 := by rw [hφ₁, hφ₂]; field_simp; ring
  have hprod : φ₁ * φ₂ = -(2 * δ / b₀ ^ 2) := by
    rw [hφ₁, hφ₂]; field_simp; linear_combination -hs2
  have hfactor : ∀ t, gamma δ a₀ b₀ t = 1 / 2 * b₀ ^ 2 * ((t - φ₁) * (t - φ₂)) := by
    intro t
    have : (t - φ₁) * (t - φ₂) = t ^ 2 - (φ₁ + φ₂) * t + φ₁ * φ₂ := by ring
    rw [this, hsum, hprod, gamma]
    field_simp
    ring
  have hc : 0 < φ₁ * φ₂ / (φ₂ - φ₁) := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₁ h₂)
    (by linarith)
  have hne : φ₁ ≠ φ₂ := by linarith
  have hφ₁0 : φ₁ ≠ 0 := h₁.ne'
  have hφ₂0 : φ₂ ≠ 0 := h₂.ne
  have hd0 : φ₂ - φ₁ ≠ 0 := by linarith
  refine ⟨φ₁, φ₂, h₁, h₂, by rw [hfactor]; ring, by rw [hfactor]; ring, fun t ht => ?_, hc,
    fun f => ?_⟩
  · rw [hfactor] at ht
    have hk : (1 / 2 : ℝ) * b₀ ^ 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hk) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  set c := φ₁ * φ₂ / (φ₂ - φ₁) with hc_def
  have hmass : c * (1 / φ₁ - 1 / φ₂) = 1 := by
    rw [hc_def]; field_simp
  -- Each branch solves the forward equation.
  have hbranch : ∀ φ, gamma δ a₀ b₀ φ = 0 → ∀ K x : ℝ,
      1 / 2 * b₀ ^ 2 * (K * φ * φ * exp (φ * (x - x₀))) - a₀ * (K * φ * exp (φ * (x - x₀))) -
        δ * (K * exp (φ * (x - x₀))) = 0 := by
    intro φ hφ K x
    rw [gamma] at hφ
    linear_combination K * exp (φ * (x - x₀)) * hφ
  constructor
  · -- A stationary density is the two-sided exponential.
    intro hf
    obtain ⟨-, hint, h1, hcont, hC2, -, -, -, -, hode, -⟩ :=
      ((stationary_density δ a₀ b₀ x₀ hδ hb₀).2 f).1 hf
    have hode' : ∀ x, x ≠ x₀ →
        deriv (deriv f) x - (φ₁ + φ₂) * deriv f x + φ₁ * φ₂ * f x = 0 := by
      intro x hx
      have := hode x hx
      rw [hsum, hprod]
      field_simp
      linear_combination 2 * this
    obtain ⟨A, B, hAB⟩ := exists_eq_of_ode isOpen_Ioi isPreconnected_Ioi hne x₀
      (hC2.mono fun x hx => mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx)))
      (fun x hx => hode' x (ne_of_gt (mem_Ioi.mp hx)))
    obtain ⟨A', B', hAB'⟩ := exists_eq_of_ode isOpen_Iio isPreconnected_Iio hne x₀
      (hC2.mono fun x hx => mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx)))
      (fun x hx => hode' x (ne_of_lt (mem_Iio.mp hx)))
    have hA := eq_zero_of_integrable_Ioi hint h₁ h₂ hAB
    have hB' := eq_zero_of_integrable_Iio hint h₁ h₂ hAB'
    have hcont' : ∀ A B : ℝ,
        Continuous fun x => A * exp (φ₁ * (x - x₀)) + B * exp (φ₂ * (x - x₀)) :=
      fun A B => by fun_prop
    have hR := eq_of_eqOn_Ioi hcont.continuousAt (hcont' A B).continuousAt hAB
    have hL := eq_of_eqOn_Iio hcont.continuousAt (hcont' A' B').continuousAt hAB'
    simp only [sub_self, mul_zero, exp_zero, mul_one] at hR hL
    have hfK : f = fun x => if x ≤ x₀ then f x₀ * exp (φ₁ * (x - x₀))
        else f x₀ * exp (φ₂ * (x - x₀)) := by
      funext x
      rcases lt_trichotomy x x₀ with hx | rfl | hx
      · rw [ite_eq_left hx.le, hAB' x hx, hB', hL, hB']; ring
      · simp
      · rw [ite_eq_right (not_le.mpr hx), hAB x hx, hA, hR, hA]; ring
    have hK : f x₀ = c := by
      rw [hfK, integral_twoSided _ h₁ h₂] at h1
      have : f x₀ = f x₀ * (c * (1 / φ₁ - 1 / φ₂)) := by rw [hmass, mul_one]
      rw [this, ← mul_assoc, mul_comm (f x₀) c, mul_assoc, h1, mul_one]
    rw [hfK, hK]
  · -- The two-sided exponential is a stationary density.
    rintro rfl
    refine ((stationary_density δ a₀ b₀ x₀ hδ hb₀).2 _).2 ⟨fun x => ?_,
      integrable_twoSided c h₁ h₂ x₀, by rw [integral_twoSided c h₁ h₂, hmass], ?_, ?_,
      c * φ₁, c * φ₂, ?_, ?_, fun x hx => ?_, ?_⟩
    · split_ifs <;> positivity
    · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun x hx => by simp [hx])
    · intro x hx
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
      · refine (ContDiffAt.congr_of_eventuallyEq (f := fun y => c * exp (φ₁ * (y - x₀)))
          (by fun_prop) ?_).contDiffWithinAt
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [ite_eq_left (le_of_lt hy)]
      · refine (ContDiffAt.congr_of_eventuallyEq (f := fun y => c * exp (φ₂ * (y - x₀)))
          (by fun_prop) ?_).contDiffWithinAt
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [ite_eq_right (not_le.mpr hy)]
    · have := (((hasDerivAt_id' x₀).sub_const x₀).const_mul φ₁).exp.const_mul c
      simp only [sub_self, mul_zero, exp_zero, one_mul, mul_one] at this
      exact this.hasDerivWithinAt.congr_of_mem (fun x hx => by rw [ite_eq_left (mem_Iic.mp hx)])
        (mem_Iic.mpr le_rfl)
    · have := (((hasDerivAt_id' x₀).sub_const x₀).const_mul φ₂).exp.const_mul c
      simp only [sub_self, mul_zero, exp_zero, one_mul, mul_one] at this
      refine this.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) (mem_Ici.mpr le_rfl)
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
      · simp
      · rw [ite_eq_right (not_le.mpr hlt)]
    · rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : (fun x => if x ≤ x₀ then c * exp (φ₁ * (x - x₀))
            else c * exp (φ₂ * (x - x₀))) =ᶠ[𝓝 x] fun y => c * exp (φ₁ * (y - x₀)) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          rw [ite_eq_left (le_of_lt hy)]
        rw [hev.deriv.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, deriv_mul_exp, deriv_mul_exp]
        exact hbranch φ₁ (by rw [hfactor]; ring) c x
      · have hev : (fun x => if x ≤ x₀ then c * exp (φ₁ * (x - x₀))
            else c * exp (φ₂ * (x - x₀))) =ᶠ[𝓝 x] fun y => c * exp (φ₂ * (y - x₀)) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          rw [ite_eq_right (not_le.mpr hy)]
        rw [hev.deriv.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, deriv_mul_exp, deriv_mul_exp]
        exact hbranch φ₂ (by rw [hfactor]; ring) c x
    · have hcd : c * (φ₂ - φ₁) = φ₁ * φ₂ := by
        rw [hc_def]; field_simp
      calc 1 / 2 * b₀ ^ 2 * (c * φ₂ - c * φ₁) = 1 / 2 * b₀ ^ 2 * (φ₁ * φ₂) := by
            rw [← hcd]; ring
        _ = -δ := by rw [hprod]; field_simp

end Domains.Economics.LogWealth
