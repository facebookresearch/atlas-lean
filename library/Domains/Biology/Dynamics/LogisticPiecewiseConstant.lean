/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import Domains.Biology.Ecology.BevertonHoltCushingHenson
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Logistic equations with piecewise constant arguments

In a population model with piecewise constant arguments, the interaction terms are frozen at the
last integer time: on each interval $n \le t < n + 1$ a density $x$ obeys
$x'(t) = x(t)\,(A_n - b\,x(t))$, with $b > 0$ and the frozen growth term $A_n$ evaluated at the
state at time $n$. On each interval this is a Bernoulli equation with an explicit solution, and
the values at integer times follow explicit difference equations.

## Main definitions

- `exactStep`: the exact one-step map $E_{A,b} : x(n) \mapsto x(n + 1)$,
  $E_{A,b}(x) = \frac{A x}{b x + (A - b x) e^{-A}}$ for $A \ne 0$ and
  $E_{0,b}(x) = \frac{x}{1 + b x}$.

## Main results

- `tendsto_exactStep`: $E_{0,b}(x)$ is the limit of $E_{A,b}(x)$ as $A \to 0$.
- `exactStep_of_hasDerivWithinAt`: a solution on $[n, n + 1]$ starting at $x(n) > 0$ stays
  positive, and $x(n + 1) = E_{A,b}(x(n))$.
- `exactStep_fixedPoint`: for $A > 0$ the positive fixed point $A/b$ of the one-step map has
  multiplier $e^{-A} \in (0, 1)$ and is locally asymptotically stable.
- `hasDerivAt_exactStep_comp`: the diagonal Jacobian entry
  $e^{-\bar A} + \frac{\partial A}{\partial x} \frac{1 - e^{-\bar A}}{b}$ of a component whose
  frozen term depends on its own density.
- `roots_norm_lt_one_iff`: both roots of $\lambda^2 - p\lambda - q$ (real $p$, $q$) lie in the
  open unit disk iff $|p| < 1 - q < 2$.

## Notes

For $A \ne 0$ the solution on an interval is the explicit logistic solution
`MathlibExt.Biology.Dynamics.Logistic.logistic` with rate $A$ and capacity $A/b$, shifted to start
at $n$; for $A = 0$ it is $x(n)/(1 + b\,x(n)\,(t - n))$. The two are identified with the given
solution through `ODE_solution_unique_of_mem_Icc_right`, whose Lipschitz bound holds for every
sign of $A$ (`eqOn_logistic_of_hasDerivWithinAt` needs a positive capacity and a nonnegative
rate). For $A \ne 0$ the one-step map is the Beverton–Holt map with growth factor
$e^{A}$ and capacity $A/b$ (`exactStep_eq_bevertonHolt`), and the attraction of its fixed point
comes from `BevertonHoltCushingHenson.exists_unique_periodic_attractor` with period one.

Not stated here: the source's five-class coronavirus model, its basic reproduction numbers, the
stability conditions of its Theorem 2, its Lyapunov function, its Allee-effect variant and its
Neimark–Sacker bifurcation; that the difference system describes the global behavior of the
continuous model at integer times; and the use of the criterion block by block for a
block-triangular Jacobian.

## References

- F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
  spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals
  138 (2020), 109931, doi:10.1016/j.chaos.2020.109931, read on PubMed Central (PMC7280153):
  Section 3, Eqs. (3)–(8) and Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LogisticPiecewiseConstant

open Real Set Filter Topology
open MathlibExt.Biology.Dynamics.Logistic (logistic hasDerivAt_logistic)
open Domains.Biology.Ecology.BevertonHoltCushingHenson (bevertonHolt orbit orbit_succ
  exists_unique_periodic_attractor)

/-- **Exact one-step map of a logistic equation with a piecewise constant argument.** For real
$A$, $b$ and $x$, the exact one-step map is $E_{A,b}(x) = \frac{A x}{b x + (A - b x) e^{-A}}$ for
$A \ne 0$ and $E_{0,b}(x) = \frac{x}{1 + b x}$, where a quotient by $0$ is read as $0$. For
$1 + b x \ne 0$, $E_{0,b}(x)$ is the limit of $E_{A,b}(x)$ as $A \to 0$ (`tendsto_exactStep`). For
$b > 0$ and $x > 0$, $E_{A,b}(x)$ is the value at time $n + 1$ of the solution of
$x'(t) = x(t)\,(A - b\,x(t))$ on $[n, n + 1]$ with $x(n) = x$ (`exactStep_of_hasDerivWithinAt`).

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Eq. (5), the one-step formula of each component. The value for $A = 0$
and its limit are derived here. -/
noncomputable def exactStep (A b x : ℝ) : ℝ :=
  if A = 0 then x / (1 + b * x) else A * x / (b * x + (A - b * x) * exp (-A))

-- The explicit solution on `[n, n + 1]` of `x' = x (A - b x)` with `x n = x₀`.
private noncomputable def sol (A b x₀ n t : ℝ) : ℝ :=
  if A = 0 then x₀ / (1 + b * x₀ * (t - n)) else logistic A (A / b) x₀ (t - n)

-- The denominator of the logistic solution with `r = A`, `K = A / b` has the sign of `A`.
private theorem logistic_denom_sign {A b x₀ s : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀) (hs : 0 ≤ s)
    (hA : A ≠ 0) : 0 < A * (A / b + x₀ * (exp (A * s) - 1)) := by
  rcases lt_or_gt_of_ne hA with hA | hA
  · have h1 : exp (A * s) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hA.le hs)
    have h2 : A / b < 0 := div_neg_of_neg_of_pos hA hb
    have h3 : x₀ * (exp (A * s) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx₀.le (by linarith)
    nlinarith
  · have h1 : 1 ≤ exp (A * s) := one_le_exp (mul_nonneg hA.le hs)
    have h2 : 0 < A / b := div_pos hA hb
    have h3 : 0 ≤ x₀ * (exp (A * s) - 1) := mul_nonneg hx₀.le (by linarith)
    nlinarith

private theorem sol_pos {A b x₀ n t : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀) (ht : n ≤ t) :
    0 < sol A b x₀ n t := by
  unfold sol
  split_ifs with hA
  · have : 0 ≤ b * x₀ * (t - n) := by
      have := sub_nonneg.2 ht
      positivity
    positivity
  · have hd := logistic_denom_sign (s := t - n) hb hx₀ (sub_nonneg.2 ht) hA
    unfold logistic
    have hnum : 0 < A * (A / b * x₀ * exp (A * (t - n))) := by
      have : 0 < A * (A / b) := by
        rcases lt_or_gt_of_ne hA with hA | hA
        · exact mul_pos_of_neg_of_neg hA (div_neg_of_neg_of_pos hA hb)
        · exact mul_pos hA (div_pos hA hb)
      have he := exp_pos (A * (t - n))
      have : A * (A / b * x₀ * exp (A * (t - n))) = A * (A / b) * x₀ * exp (A * (t - n)) := by ring
      rw [this]
      positivity
    have key : A / b * x₀ * exp (A * (t - n)) / (A / b + x₀ * (exp (A * (t - n)) - 1)) =
        (A * (A / b * x₀ * exp (A * (t - n)))) / (A * (A / b + x₀ * (exp (A * (t - n)) - 1))) := by
      rw [mul_div_mul_left _ _ hA]
    rw [key]
    exact div_pos hnum hd

private theorem hasDerivAt_sol {A b x₀ n t : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀) (ht : n ≤ t) :
    HasDerivAt (sol A b x₀ n) (sol A b x₀ n t * (A - b * sol A b x₀ n t)) t := by
  by_cases hA : A = 0
  · have hden : 0 < 1 + b * x₀ * (t - n) := by
      have : 0 ≤ b * x₀ * (t - n) := by
        have := sub_nonneg.2 ht
        positivity
      linarith
    have hf : sol A b x₀ n = fun s => x₀ / (1 + b * x₀ * (s - n)) := by
      funext s
      simp [sol, hA]
    rw [hf]
    have hd : HasDerivAt (fun s => 1 + b * x₀ * (s - n)) (b * x₀) t := by
      have := (((hasDerivAt_id t).sub_const n).const_mul (b * x₀)).const_add 1
      simpa using this
    refine ((hasDerivAt_const t x₀).div hd hden.ne').congr_deriv ?_
    simp only [hA]
    field_simp
    ring
  · have hK : A / b ≠ 0 := div_ne_zero hA hb.ne'
    have hden : A / b + x₀ * (exp (A * (t - n)) - 1) ≠ 0 := by
      intro h
      have := logistic_denom_sign (s := t - n) hb hx₀ (sub_nonneg.2 ht) hA
      rw [h, mul_zero] at this
      exact lt_irrefl 0 this
    have hf : sol A b x₀ n = fun s => logistic A (A / b) x₀ (s - n) := by
      funext s
      simp [sol, hA]
    rw [hf]
    have h1 := hasDerivAt_logistic (r := A) (x₀ := x₀) hK hden
    have h2 : HasDerivAt (fun s => s - n) 1 t := (hasDerivAt_id t).sub_const n
    have h3 := h1.comp t h2
    refine h3.congr_deriv ?_
    field_simp

-- Two solutions of `x' = x (A - b x)` on `[n, n + 1]`, with right derivatives on `[n, n + 1)`,
-- that agree at `n` agree on `[n, n + 1]`.
private theorem eqOn_of_hasDerivWithinAt {A b n : ℝ} {x y : ℝ → ℝ}
    (hxc : ContinuousOn x (Icc n (n + 1))) (hyc : ContinuousOn y (Icc n (n + 1)))
    (hxd : ∀ t ∈ Ico n (n + 1), HasDerivWithinAt x (x t * (A - b * x t)) (Ici t) t)
    (hyd : ∀ t ∈ Ico n (n + 1), HasDerivWithinAt y (y t * (A - b * y t)) (Ici t) t)
    (h0 : x n = y n) : EqOn x y (Icc n (n + 1)) := by
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set M := max Cx Cy
  have hLip : ∀ t ∈ Ico n (n + 1), LipschitzOnWith (Real.toNNReal (|A| + 2 * |b| * M))
      (fun u : ℝ => u * (A - b * u)) (Metric.closedBall 0 M) := by
    intro _ _
    apply LipschitzOnWith.of_dist_le'
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu hv
    rw [Real.dist_eq, Real.dist_eq]
    have hfac : u * (A - b * u) - v * (A - b * v) = (u - v) * (A - b * (u + v)) := by ring
    rw [hfac, abs_mul]
    have h1 : |A - b * (u + v)| ≤ |A| + 2 * |b| * M := by
      calc |A - b * (u + v)| ≤ |A| + |b * (u + v)| := abs_sub _ _
        _ = |A| + |b| * |u + v| := by rw [abs_mul]
        _ ≤ |A| + |b| * (2 * M) := by
          gcongr
          calc |u + v| ≤ |u| + |v| := abs_add_le _ _
            _ ≤ M + M := add_le_add hu hv
            _ = 2 * M := by ring
        _ = |A| + 2 * |b| * M := by ring
    calc |u - v| * |A - b * (u + v)| ≤ |u - v| * (|A| + 2 * |b| * M) := by gcongr
      _ = (|A| + 2 * |b| * M) * |u - v| := by ring
  have hmem : ∀ (f : ℝ → ℝ) (C : ℝ), (∀ t ∈ Icc n (n + 1), ‖f t‖ ≤ C) → C ≤ M →
      ∀ t ∈ Ico n (n + 1), f t ∈ Metric.closedBall (0 : ℝ) M := by
    intro f C hC hCM t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC t (Ico_subset_Icc_self ht)).trans hCM
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ u => u * (A - b * u))
    (s := fun _ => Metric.closedBall 0 M) hLip hxc hxd (hmem x Cx hCx (le_max_left _ _)) hyc hyd
    (hmem y Cy hCy (le_max_right _ _)) h0

private theorem sol_one {A b x₀ n : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀) :
    sol A b x₀ n (n + 1) = exactStep A b x₀ := by
  unfold sol exactStep
  split_ifs with hA
  · simp
  · have hd := logistic_denom_sign (s := 1) hb hx₀ zero_le_one hA
    rw [mul_one] at hd
    have hden : A / b + x₀ * (exp A - 1) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hd
      exact lt_irrefl 0 hd
    have hden' : b * x₀ + (A - b * x₀) * exp (-A) ≠ 0 := by
      have : b * x₀ + (A - b * x₀) * exp (-A) = b * exp (-A) * (A / b + x₀ * (exp A - 1)) := by
        rw [exp_neg]
        field_simp
        ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero hb.ne' (exp_pos _).ne') hden
    simp only [add_sub_cancel_left, mul_one, logistic]
    rw [div_eq_div_iff hden hden', exp_neg]
    field_simp
    ring

/-- **Exact discretization of a logistic equation with a piecewise constant argument.** Let
$A$, $b$ and $n$ be real with $b > 0$, and let $x$ be continuous on $[n, n + 1]$ with right
derivative $x(t)\,(A - b\,x(t))$ at every $t \in [n, n + 1)$: the equation
$x' = x\,(A_n - b\,x)$ on $[n, n + 1)$ with the frozen growth term $A_n = A$. If $x(n) > 0$, then
$x(t) > 0$ for every $t \in [n, n + 1]$, and $x(n + 1) = E_{A,b}(x(n))$ (`exactStep`), that is,
$x(n + 1) = \frac{A\,x(n)}{b\,x(n) + (A - b\,x(n))\,e^{-A}}$ for $A \ne 0$ and
$x(n + 1) = \frac{x(n)}{1 + b\,x(n)}$ for $A = 0$.

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Eqs. (3)–(5): the positivity of solutions with positive initial values,
and the difference system obtained from the Bernoulli equations, for the components of a five-class
model. The case $A = 0$ and the uniqueness of the solution on an interval are derived here. -/
theorem exactStep_of_hasDerivWithinAt {A b n : ℝ} (hb : 0 < b) {x : ℝ → ℝ}
    (hc : ContinuousOn x (Icc n (n + 1)))
    (hd : ∀ t ∈ Ico n (n + 1), HasDerivWithinAt x (x t * (A - b * x t)) (Ici t) t)
    (hx : 0 < x n) :
    (∀ t ∈ Icc n (n + 1), 0 < x t) ∧ x (n + 1) = exactStep A b (x n) := by
  have hsd : ∀ t, n ≤ t → HasDerivAt (sol A b (x n) n)
      (sol A b (x n) n t * (A - b * sol A b (x n) n t)) t :=
    fun t ht => hasDerivAt_sol hb hx ht
  have hsc : ContinuousOn (sol A b (x n) n) (Icc n (n + 1)) :=
    fun t ht => (hsd t ht.1).continuousAt.continuousWithinAt
  have h0 : x n = sol A b (x n) n n := by
    unfold sol
    split_ifs with hA
    · simp
    · simp [MathlibExt.Biology.Dynamics.Logistic.logistic_zero _ (div_ne_zero hA hb.ne')]
  have heq := eqOn_of_hasDerivWithinAt hc hsc hd
    (fun t ht => (hsd t ht.1).hasDerivWithinAt) h0
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [heq ht]
    exact sol_pos hb hx ht.1
  · rw [heq ⟨by linarith, le_rfl⟩, sol_one hb hx]

-- For `A ≠ 0` the one-step map is the rational map `x ↦ A x / (b x + (A - b x) e^{-A})`.
private theorem exactStep_of_ne {A b : ℝ} (hA : A ≠ 0) (x : ℝ) :
    exactStep A b x = A * x / (b * x + (A - b * x) * exp (-A)) := by
  simp [exactStep, hA]

-- For `A ≠ 0` and `b ≠ 0`, the one-step map is the Beverton–Holt map with growth factor `e^A` and
-- carrying capacity `A / b`.
theorem exactStep_eq_bevertonHolt {A b : ℝ} (hA : A ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    exactStep A b x = bevertonHolt (exp A) (A / b) x := by
  rw [exactStep_of_ne hA, bevertonHolt]
  have hrel : b * x + (A - b * x) * exp (-A) = b * exp (-A) * (A / b + (exp A - 1) * x) := by
    rw [exp_neg]
    field_simp
    ring
  by_cases h : A / b + (exp A - 1) * x = 0
  · rw [hrel, h, mul_zero, div_zero, div_zero]
  · rw [hrel, div_eq_div_iff (mul_ne_zero (mul_ne_zero hb (exp_pos _).ne') h) h, exp_neg]
    field_simp

private theorem iterate_exactStep_eq_orbit {A b : ℝ} (hA : A ≠ 0) (hb : b ≠ 0) (x₀ : ℝ) (k : ℕ) :
    (exactStep A b)^[k] x₀ = orbit (exp A) (fun _ => A / b) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orbit_succ, exactStep_eq_bevertonHolt hA hb, bevertonHolt]

/-- **The exact one-step map at $A = 0$ as a limit.** For real $b$ and $x$ with $1 + b x \ne 0$,
$E_{A,b}(x) = \frac{A x}{b x + (A - b x) e^{-A}}$ (`exactStep`) tends to
$E_{0,b}(x) = \frac{x}{1 + b x}$ as $A \to 0$ with $A \ne 0$.

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Eq. (5), the one-step formula of each component. The limit is derived
here. -/
theorem tendsto_exactStep {b x : ℝ} (h : 1 + b * x ≠ 0) :
    Tendsto (fun A => exactStep A b x) (𝓝[≠] 0) (𝓝 (exactStep 0 b x)) := by
  have hslope : Tendsto (fun A : ℝ => (exp (-A) - 1) / A) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun A : ℝ => exp (-A)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have := hd.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul, neg_zero, exp_zero] at this
    refine this.congr fun A => ?_
    rw [inv_mul_eq_div]
  have hlim : Tendsto (fun A : ℝ => x / (b * x * (-((exp (-A) - 1) / A)) + exp (-A))) (𝓝[≠] 0)
      (𝓝 (x / (b * x * (-(-1)) + exp (-0)))) := by
    refine tendsto_const_nhds.div ((tendsto_const_nhds.mul hslope.neg).add ?_) ?_
    · exact ((continuous_exp.comp continuous_neg).tendsto 0).mono_left nhdsWithin_le_nhds
    · simpa [add_comm] using h
  have hval : x / (b * x * (-(-1)) + exp (-0)) = exactStep 0 b x := by
    simp [exactStep, add_comm]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  have hA' : A ≠ 0 := hA
  rw [exactStep_of_ne hA']
  have : b * x * (-((exp (-A) - 1) / A)) + exp (-A) = (b * x + (A - b * x) * exp (-A)) / A := by
    field_simp
    ring
  rw [this, div_div_eq_mul_div, mul_comm]

/-- **Fixed point and multiplier of the exact one-step map.** Let $A > 0$ and $b > 0$, and let
$f = E_{A,b}$ (`exactStep`), $f(x) = \frac{A x}{b x + (A - b x) e^{-A}}$, the one-step map of a
density whose frozen growth term $A$ does not depend on it. Then $x^* = A/b$ is a positive fixed
point of $f$ with $f'(x^*) = e^{-A}$ and $e^{-A} \in (0, 1)$, and $x^*$ is locally asymptotically
stable: for every $\varepsilon > 0$ there is $\delta > 0$ such that $|f^k(x_0) - x^*| < \varepsilon$
for every $k \in \mathbb N$ whenever $|x_0 - x^*| < \delta$, and there is $\delta > 0$ such that
$f^k(x_0) \to x^*$ as $k \to \infty$ whenever $|x_0 - x^*| < \delta$.

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Eq. (6), the diagonal entries $e^{-\bar\psi_1}$, $e^{-\bar\psi_3}$ and
$e^{-\bar\psi_5}$ of the Jacobian at the positive equilibrium, for components whose frozen term does
not involve their own density. The fixed point, the multiplier and the local asymptotic stability of
the scalar map are derived here. -/
theorem exactStep_fixedPoint {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    0 < A / b ∧ exactStep A b (A / b) = A / b ∧ HasDerivAt (exactStep A b) (exp (-A)) (A / b) ∧
      exp (-A) ∈ Ioo 0 1 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀, |x₀ - A / b| < δ →
        ∀ k : ℕ, |(exactStep A b)^[k] x₀ - A / b| < ε) ∧
      ∃ δ > 0, ∀ x₀, |x₀ - A / b| < δ →
        Tendsto (fun k : ℕ => (exactStep A b)^[k] x₀) atTop (𝓝 (A / b)) := by
  set K := A / b with hK
  have hKpos : 0 < K := div_pos hA hb
  have hfix : exactStep A b K = K := by
    rw [exactStep_of_ne hA.ne', hK]
    field_simp
    ring
  -- Each step moves a positive density closer to `K`, and keeps it positive.
  have hν : 1 < exp A := one_lt_exp_iff.2 hA
  have hstep : ∀ x, 0 < x → 0 < exactStep A b x ∧ |exactStep A b x - K| ≤ |x - K| := by
    intro x hx
    have hden : K < K + (exp A - 1) * x := by nlinarith
    have hform : exactStep A b x - K = K * (x - K) / (K + (exp A - 1) * x) := by
      rw [exactStep_eq_bevertonHolt hA.ne' hb.ne', bevertonHolt, ← hK]
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · rw [exactStep_eq_bevertonHolt hA.ne' hb.ne', bevertonHolt, ← hK]
      have : 0 < K + (exp A - 1) * x := by linarith
      positivity
    · rw [hform, abs_div, abs_mul, abs_of_pos hKpos,
        abs_of_pos (by linarith : 0 < K + (exp A - 1) * x)]
      rw [div_le_iff₀ (by linarith)]
      have := abs_nonneg (x - K)
      nlinarith
  have hiter : ∀ x₀, 0 < x₀ → ∀ k : ℕ, 0 < (exactStep A b)^[k] x₀ ∧
      |(exactStep A b)^[k] x₀ - K| ≤ |x₀ - K| := by
    intro x₀ hx₀ k
    induction k with
    | zero => exact ⟨hx₀, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hstep _ ih.1
      exact ⟨h1, h2.trans ih.2⟩
  have hpos_of : ∀ x₀, |x₀ - K| < K → 0 < x₀ := by
    intro x₀ h
    have := neg_abs_le (x₀ - K)
    linarith
  refine ⟨hKpos, hfix, ?_, ⟨exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 hA)⟩, ?_, ?_⟩
  · -- The derivative of the rational map at `K`.
    have hf : exactStep A b = fun x => A * x / (b * x + (A - b * x) * exp (-A)) :=
      funext (exactStep_of_ne hA.ne')
    rw [hf]
    have hnum : HasDerivAt (fun x => A * x) A K := by
      simpa using (hasDerivAt_id K).const_mul A
    have hden : HasDerivAt (fun x => b * x + (A - b * x) * exp (-A)) (b - b * exp (-A)) K := by
      have h1 : HasDerivAt (fun x => b * x) b K := by simpa using (hasDerivAt_id K).const_mul b
      have h2 : HasDerivAt (fun x => (A - b * x) * exp (-A)) (-b * exp (-A)) K := by
        have := ((h1.const_sub A).mul_const (exp (-A)))
        simpa using this
      have := h1.add h2
      convert this using 1
      ring
    have hD : b * K + (A - b * K) * exp (-A) = A := by
      rw [hK]
      field_simp
      ring
    refine (hnum.div hden (by rw [hD]; exact hA.ne')).congr_deriv ?_
    rw [hD, hK]
    field_simp
    ring
  · intro ε hε
    refine ⟨min ε K, lt_min hε hKpos, fun x₀ hx₀ k => ?_⟩
    have hx₀pos := hpos_of x₀ (lt_of_lt_of_le hx₀ (min_le_right _ _))
    exact lt_of_le_of_lt (hiter x₀ hx₀pos k).2 (lt_of_lt_of_le hx₀ (min_le_left _ _))
  · refine ⟨K, hKpos, fun x₀ hx₀ => ?_⟩
    have hx₀pos := hpos_of x₀ hx₀
    obtain ⟨y, hy, hyp, hyu, hconv⟩ := exists_unique_periodic_attractor (ν := exp A) hν
      (p := 1) one_pos (K := fun _ => K) (fun _ => hKpos) (fun _ => rfl)
    -- The constant orbit at `K` is the unique `1`-periodic positive orbit.
    have hKorb : ∀ k : ℕ, orbit (exp A) (fun _ => K) K k = K := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [orbit_succ, ih, ← bevertonHolt, ← exactStep_eq_bevertonHolt hA.ne' hb.ne', hfix]
    have hyK : y = K := (hyu K hKpos fun k => by rw [hKorb, hKorb]).symm
    have h := hconv x₀ hx₀pos
    simp only [hyK, hKorb] at h
    have h' := h.add_const K
    simp only [sub_add_cancel, zero_add] at h'
    refine h'.congr fun k => ?_
    rw [iterate_exactStep_eq_orbit hA.ne' hb.ne']

/-- **Diagonal Jacobian entry of the exact one-step map of a coupled system.** Let $b > 0$, and
let $A : \mathbb R \to \mathbb R$ be the frozen growth term of a density $x$ as a function of $x$,
the other densities held fixed, with derivative $A'$ (the partial derivative
$\partial A / \partial x$) at a point $x^* > 0$ where $x^* = \bar A / b$, $\bar A = A(x^*)$ (a
positive equilibrium of that component). Then the map $x \mapsto E_{A(x),b}(x)$ (`exactStep`), the
component's one-step map $x(n) \mapsto x(n + 1)$, has derivative
$e^{-\bar A} + A' \, \frac{1 - e^{-\bar A}}{b}$ at $x^*$ (its diagonal Jacobian entry), and this
derivative equals $e^{-\bar A}$ if and only if $A' = 0$.

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Eq. (6), the diagonal entry $a_{44}$ of the intermediate host, whose
frozen term involves its own density. The formula for a general frozen term is derived here. -/
theorem hasDerivAt_exactStep_comp {A : ℝ → ℝ} {A' b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hA : HasDerivAt A A' x) (heq : A x = b * x) :
    HasDerivAt (fun y => exactStep (A y) b y) (exp (-A x) + A' * (1 - exp (-A x)) / b) x ∧
      (exp (-A x) + A' * (1 - exp (-A x)) / b = exp (-A x) ↔ A' = 0) := by
  have hAx : 0 < A x := by rw [heq]; positivity
  have hne : ∀ᶠ y in 𝓝 x, A y ≠ 0 :=
    (hA.continuousAt.eventually (lt_mem_nhds hAx)).mono fun y hy => hy.ne'
  have hev : (fun y => A y * y / (b * y + (A y - b * y) * exp (-A y))) =ᶠ[𝓝 x]
      fun y => exactStep (A y) b y :=
    hne.mono fun y hy => (exactStep_of_ne hy y).symm
  refine ⟨?_, ?_⟩
  · have hnum : HasDerivAt (fun y => A y * y) (A' * x + A x * 1) x := hA.mul (hasDerivAt_id x)
    have hE : HasDerivAt (fun y => exp (-A y)) (exp (-A x) * (-A')) x := hA.neg.exp
    have hden : HasDerivAt (fun y => b * y + (A y - b * y) * exp (-A y))
        (b * 1 + ((A' - b * 1) * exp (-A x) + (A x - b * x) * (exp (-A x) * (-A')))) x :=
      ((hasDerivAt_id x).const_mul b).add
        ((hA.sub ((hasDerivAt_id x).const_mul b)).mul hE)
    have hD : b * x + (A x - b * x) * exp (-A x) = A x := by rw [heq]; ring
    have h := (hnum.div hden (by rw [hD]; exact hAx.ne')).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [hD]
    have hb' : b ≠ 0 := hb.ne'
    rw [heq]
    field_simp
    ring
  · have h1 : 1 - exp (-A x) ≠ 0 := by
      have := exp_lt_one_iff.2 (neg_lt_zero.2 hAx)
      linarith
    constructor
    · intro h
      have h2 : A' * (1 - exp (-A x)) / b = 0 := by linarith
      rcases div_eq_zero_iff.1 h2 with h3 | h3
      · exact (mul_eq_zero.1 h3).resolve_right h1
      · exact absurd h3 hb.ne'
    · intro h
      rw [h]
      ring

/-- **Schur–Cohn criterion for a real quadratic.** For real $p$ and $q$, every complex root
$\lambda$ of $\lambda^2 - p\lambda - q = 0$ satisfies $|\lambda| < 1$ if and only if
$|p| < 1 - q < 2$.

Source: F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and
spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138
(2020), 109931, Section 3, Theorem 1, condition (11), stated there for $p, q > 0$. The criterion for
all real $p$ and $q$ is derived here. -/
theorem roots_norm_lt_one_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 - p * z - q = 0 → ‖z‖ < 1) ↔ |p| < 1 - q ∧ 1 - q < 2 := by
  constructor
  · intro h
    by_cases hD : p ^ 2 + 4 * q < 0
    · -- A pair of complex conjugate roots, of squared modulus `-q`.
      set s := Real.sqrt (-(p ^ 2 + 4 * q)) with hs
      have hs2 : s ^ 2 = -(p ^ 2 + 4 * q) := Real.sq_sqrt (by linarith)
      have hroot : (⟨p / 2, s / 2⟩ : ℂ) ^ 2 - p * ⟨p / 2, s / 2⟩ - q = 0 := by
        apply Complex.ext
        · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          nlinarith [hs2]
        · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          ring
      have hn := h _ hroot
      have hn2 : ‖(⟨p / 2, s / 2⟩ : ℂ)‖ ^ 2 = -q := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only
        nlinarith [hs2]
      have hq : -q < 1 := by
        have := norm_nonneg (⟨p / 2, s / 2⟩ : ℂ)
        nlinarith
      refine ⟨?_, by linarith⟩
      have hq0 : 0 < 1 - q := by nlinarith [sq_nonneg p]
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (1 + q)]
    · -- Two real roots `(p ± √(p² + 4 q)) / 2`.
      rw [not_lt] at hD
      set s := Real.sqrt (p ^ 2 + 4 * q) with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = p ^ 2 + 4 * q := Real.sq_sqrt hD
      have hroot : ∀ r : ℝ, r ^ 2 - p * r - q = 0 → |r| < 1 := by
        intro r hr
        have := h r (by exact_mod_cast hr)
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
      have h1 := hroot ((p + s) / 2) (by nlinarith [hs2])
      have h2 := hroot ((p - s) / 2) (by nlinarith [hs2])
      rw [abs_lt] at h1 h2
      have hp2 : p < 2 := by linarith
      have hp2' : -2 < p := by linarith
      have hq1 : q < 1 - p := by nlinarith
      have hq2 : q < 1 + p := by nlinarith
      refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
      nlinarith
  · rintro ⟨h1, h2⟩ z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at hre
    simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sub_zero] at him
    rw [abs_lt] at h1
    by_cases hi : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      rw [hi] at hre
      constructor
      · by_contra hc
        rw [not_lt] at hc
        nlinarith
      · by_contra hc
        rw [not_lt] at hc
        nlinarith
    · have hp : p = 2 * z.re := by
        have H : z.im * (2 * z.re - p) = 0 := by linarith
        exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hi)).symm
      have hn : ‖z‖ ^ 2 = -q := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        rw [hp] at hre
        nlinarith
      have := norm_nonneg z
      nlinarith

end Domains.Biology.Dynamics.LogisticPiecewiseConstant
