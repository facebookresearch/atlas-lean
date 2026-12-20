/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Real.Sqrt
import Domains.Biology.Dynamics.MichaelisMenten.UniformBound
import MathlibExt.Analysis.ODE.CooperativeComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.Compact

/-!
# Pseudo-first-order kinetics of the Michaelis–Menten reaction at low substrate

For the irreversible mechanism `S + E ⇌ C → P + E` with rate constants `k₁, k₋₁, k₂ > 0` (`k₁`,
`kb`, `k₂` in Lean), total enzyme `e₀ > 0` and initial data `(s, c)(0) = (s₀, 0)` with `s₀ > 0`,
freezing the free enzyme at `e₀` turns the Michaelis–Menten equations into the linear
(pseudo-first-order) system `s' = -k₁ e₀ s + k₋₁ c`, `c' = k₁ e₀ s - (k₋₁ + k₂) c`
(`IsLinearSolution`), the source's system (2) (§1, p. 2) (not read; unverified). With
`K_S = k₋₁/k₁`, `K_M = (k₋₁ + k₂)/k₁` and `K = k₂/k₁`, as in the source's (4) (p. 4)
(not read; unverified), this file proves the following statements of Eilertsen, Schnell and Walcher,
who work with positive parameters (§1, p. 2) (not read; unverified): Lemma 2 (p. 5)
(not read; unverified) for this system and its two comparison systems, the solution formula (7) with
Proposition 2(a)–(c) (p. 7) (not read; unverified), Proposition 2(d) (p. 7) (not read; unverified)
without its condition `s₀ < K`, Proposition 2(e) (p. 7) (not read; unverified), and explicit forms
of the approximations of Proposition 3 (p. 10) (not read; unverified).

## Main results

* `isLinearSolution_explicit`, `IsLinearSolution.eq_explicit`: the solution of the linear system
  from `(s₀, 0)` is the explicit two-exponential pair (`linearSubstrate`, `linearComplex`) with
  rates `slowRate`, `fastRate` `= (k₁/2)((K_M + e₀) ∓ √((K_M - e₀)² + 4 K_S e₀))` (Lemma 2, p. 5;
  (7) and Proposition 2(a), p. 7) (not read; unverified); `slowRate_pos_lt_fastRate`: the rates are
  real, positive and distinct.
* `isLinearSolution_low_up`: replacing `K_M` by `K_M + s₀`, respectively `K_S` by `K_S + s₀`, in the
  explicit pair gives the solutions of the two comparison systems (Lemma 1(b), (c), p. 4;
  Proposition 2(b), (c), p. 7) (not read; unverified).
* `sandwich`: every Michaelis–Menten solution from `(s₀, 0)`, and the linear solution, lie between
  the two comparison pairs for all `t ≥ 0`. The source bounds the Michaelis–Menten solution in this
  way for every `s₀` (Lemma 1(b), (c), p. 4) (not read; unverified) and states all eight
  inequalities for `s₀ < K` (Proposition 2(d), p. 7) (not read; unverified); the bounds on the
  linear solution for `s₀ ≥ K` are derived here.
* `abs_sub_explicit_le` (derived here): for `s₀ ≤ K`, explicitly,
  `|s - s*| ≤ (K_S + K_M)/(e₀ K) · s₀²` and `|c - c*| ≤ (2/K) · s₀²` for all `t ≥ 0`.
* `exists_uniform_error`: the uniform `O(s₀)` relative error over a compact parameter set, as
  Proposition 2(e) (p. 7) (not read; unverified) states it.
* `timescale_separation`: with `ε = 4 K e₀ / (K_M + e₀)²`, the left side of the source's condition
  (10) (p. 9) (not read; unverified), explicit forms of the approximations of the slow eigenvalue,
  of the reduced equation and of the slow eigenspace that Proposition 3 with (11)–(14) (p. 10)
  (not read; unverified) states for `ε` much smaller than `1`; the explicit bounds are derived here.
* `pseudoFirstOrder_approximation`: the explicit solution, the sandwich, the uniform error and the
  timescale statements together.

## Implementation notes

`IsLinearSolution` has the form of `IsSolution` in `Domains.Biology.Dynamics.MichaelisMenten` and of
`IsSolutionOn` in `Domains.Biology.Dynamics.MichaelisMenten.QSSAContract`, with the free enzyme held
at `e₀`. The bodies of `slowRate`, `fastRate`, `linearSubstrate` and `linearComplex` are not
exported; `slowRate_def`, `fastRate_def`, `linearSubstrate_def` and `linearComplex_def` unfold them.

## References

* [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
  concentrations: Pseudo-first-order kinetics and conditions for timescale
  separation*][eilertsen2024lowsubstrate] (not read; unverified)
-/

/- Proof outline (an ordinary comment). All comparisons go through
`CooperativeComparison.nonneg_of_mulVec_le_deriv`: a pair satisfying a 2×2 linear differential
inequality with nonnegative off-diagonal coefficients stays nonnegative. The differences between a
Michaelis–Menten solution and the comparison pairs satisfy such inequalities in the region
`0 ≤ s ≤ s₀`, `0 ≤ c`, which the solution never leaves (`IsSolution.substrate_pos`,
`IsSolution.complex_nonneg`, `IsSolution.substrate_le`). This replaces the source's appeal to
Kamke's comparison theorem (Proposition 1, pp. 3–4; Lemma 1(b), (c), p. 4) (not read; unverified).
Like the source's Lemma 1 (p. 4) (not read; unverified), it needs no condition `s₀ < K`, and it
bounds the linear solution in the same way for every `s₀`. For the error bound, the gap
`(s_up - s_low, c_up - c_low)` solves the linear system forced by `k₁ s₀ (c_up, c_low)`; for
`s₀ ≤ K` both forcing terms are at most `k₁ s₀²`, and comparison with the constant pair
`-k₁ s₀² A⁻¹ (1, 1)`, `A` the matrix of the linear system, bounds the gap. The source instead bounds
the coefficients of the explicit solutions over a compact parameter set and leaves its constant
implicit (proof of Proposition 2(e), p. 8; Remark 4, p. 9) (not read; unverified). Uniqueness for
the linear system also follows from the comparison lemma. The timescale bounds come from
`(1 - x)(1 + x/2) ≤ √(1 - x) ≤ 1 - x/2` for `0 ≤ x ≤ 1`, applied to
`√((K_M - e₀)² + 4 K_S e₀) = (K_M + e₀) √(1 - ε)`. -/

public section

open Set Real

namespace Domains.Biology.Dynamics.MichaelisMentenLowSubstrate

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-! ### The linear system and its explicit solution -/

/-- **Pseudo-first-order Michaelis–Menten system.** For real numbers $k_1, k_{-1}, k_2$ (rate
constants) and $e_0$ (total enzyme), a pair $(s, c)$ of real functions solves on $t \ge 0$ the
linear system $\dot s = -k_1 e_0 s + k_{-1} c$, $\dot c = k_1 e_0 s - (k_{-1} + k_2) c$.

Source: introduced here, for the linear system (2) of [J. Eilertsen, S. Schnell and S. Walcher, *The
Michaelis–Menten reaction at low substrate concentrations: Pseudo-first-order kinetics and
conditions for timescale separation* (§1, (2), p. 2)][eilertsen2024lowsubstrate]
(not read; unverified), which is defined there for positive $k_1, k_{-1}, k_2, e_0$ (§1, p. 2)
(not read; unverified). -/
structure IsLinearSolution (k₁ kb k₂ e₀ : ℝ) (s c : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) e₀) t
  hasDerivAt_complex : ∀ t, 0 ≤ t → HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) e₀) t

/-- **Slow rate of the pseudo-first-order Michaelis–Menten system.** For
$k_1, K_S, K_M, e_0 \in \mathbb{R}$ it is
$\frac{k_1}{2}\bigl((K_M + e_0) - \sqrt{(K_M - e_0)^2 + 4 K_S e_0}\bigr)$, with $\sqrt{y}$ read as
$0$ for $y < 0$.

Source: introduced here, for the rate of the first exponential in the solution formula (7) of [J.
Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (§2.2, (7),
p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated there for positive
$k_1, k_{-1}, k_2, e_0$ with $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$ (§1, p. 2; (4), p. 4)
(not read; unverified). -/
noncomputable def slowRate (k₁ KS KM e₀ : ℝ) : ℝ :=
  k₁ / 2 * ((KM + e₀) - √((KM - e₀) ^ 2 + 4 * KS * e₀))

/-- **Fast rate of the pseudo-first-order Michaelis–Menten system.** For
$k_1, K_S, K_M, e_0 \in \mathbb{R}$ it is
$\frac{k_1}{2}\bigl((K_M + e_0) + \sqrt{(K_M - e_0)^2 + 4 K_S e_0}\bigr)$, with $\sqrt{y}$ read as
$0$ for $y < 0$.

Source: introduced here, for the rate of the second exponential in the solution formula (7) of [J.
Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (§2.2, (7),
p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated there for positive
$k_1, k_{-1}, k_2, e_0$ with $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$ (§1, p. 2; (4), p. 4)
(not read; unverified). -/
noncomputable def fastRate (k₁ KS KM e₀ : ℝ) : ℝ :=
  k₁ / 2 * ((KM + e₀) + √((KM - e₀) ^ 2 + 4 * KS * e₀))

/-- **Explicit substrate of the pseudo-first-order Michaelis–Menten system.** For
$k_1, K_S, K_M, e_0, s_0, t \in \mathbb{R}$, with $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$, slow rate
$r_1 = \frac{k_1}{2}(K_M + e_0 - q)$ and fast rate $r_2 = \frac{k_1}{2}(K_M + e_0 + q)$, it is
$\frac{s_0}{2q}\bigl((K_M - e_0 + q) e^{-r_1 t} + (q - (K_M - e_0)) e^{-r_2 t}\bigr)$, with
$\sqrt{y}$ read as $0$ for $y < 0$ and $x/0$ read as $0$.

Source: introduced here, for the substrate $s^*$ of the solution formula (7) of [J. Eilertsen, S.
Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate concentrations:
Pseudo-first-order kinetics and conditions for timescale separation* (§2.2, (7),
p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated there for positive
$k_1, k_{-1}, k_2, e_0, s_0$ with $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$ (§1, p. 2; (4),
p. 4) (not read; unverified). -/
noncomputable def linearSubstrate (k₁ KS KM e₀ s₀ t : ℝ) : ℝ :=
  s₀ / (2 * √((KM - e₀) ^ 2 + 4 * KS * e₀)) *
    ((KM - e₀ + √((KM - e₀) ^ 2 + 4 * KS * e₀)) * exp (-(slowRate k₁ KS KM e₀ * t)) +
      (√((KM - e₀) ^ 2 + 4 * KS * e₀) - (KM - e₀)) * exp (-(fastRate k₁ KS KM e₀ * t)))

/-- **Explicit complex of the pseudo-first-order Michaelis–Menten system.** For
$k_1, K_S, K_M, e_0, s_0, t \in \mathbb{R}$, with $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$, slow rate
$r_1 = \frac{k_1}{2}(K_M + e_0 - q)$ and fast rate $r_2 = \frac{k_1}{2}(K_M + e_0 + q)$, it is
$\frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$, with $\sqrt{y}$ read as $0$ for
$y < 0$ and $x/0$ read as $0$.

Source: introduced here, for the complex $c^*$ of the solution formula (7) of [J. Eilertsen, S.
Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate concentrations:
Pseudo-first-order kinetics and conditions for timescale separation* (§2.2, (7),
p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated there for positive
$k_1, k_{-1}, k_2, e_0, s_0$ with $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$ (§1, p. 2; (4),
p. 4) (not read; unverified). -/
noncomputable def linearComplex (k₁ KS KM e₀ s₀ t : ℝ) : ℝ :=
  s₀ / (2 * √((KM - e₀) ^ 2 + 4 * KS * e₀)) *
    (2 * e₀ * exp (-(slowRate k₁ KS KM e₀ * t)) - 2 * e₀ * exp (-(fastRate k₁ KS KM e₀ * t)))

-- The bodies of the four definitions above are not exported; these lemmas unfold them.

theorem slowRate_def (k₁ KS KM e₀ : ℝ) :
    slowRate k₁ KS KM e₀ = k₁ / 2 * ((KM + e₀) - √((KM - e₀) ^ 2 + 4 * KS * e₀)) := by
  rw [slowRate]

theorem fastRate_def (k₁ KS KM e₀ : ℝ) :
    fastRate k₁ KS KM e₀ = k₁ / 2 * ((KM + e₀) + √((KM - e₀) ^ 2 + 4 * KS * e₀)) := by
  rw [fastRate]

theorem linearSubstrate_def (k₁ KS KM e₀ s₀ t : ℝ) :
    linearSubstrate k₁ KS KM e₀ s₀ t = s₀ / (2 * √((KM - e₀) ^ 2 + 4 * KS * e₀)) *
      ((KM - e₀ + √((KM - e₀) ^ 2 + 4 * KS * e₀)) * exp (-(slowRate k₁ KS KM e₀ * t)) +
        (√((KM - e₀) ^ 2 + 4 * KS * e₀) - (KM - e₀)) * exp (-(fastRate k₁ KS KM e₀ * t))) := by
  rw [linearSubstrate]

theorem linearComplex_def (k₁ KS KM e₀ s₀ t : ℝ) :
    linearComplex k₁ KS KM e₀ s₀ t = s₀ / (2 * √((KM - e₀) ^ 2 + 4 * KS * e₀)) *
      (2 * e₀ * exp (-(slowRate k₁ KS KM e₀ * t)) -
        2 * e₀ * exp (-(fastRate k₁ KS KM e₀ * t))) := by
  rw [linearComplex]

/-! ### Algebra of the explicit solution -/

/-- If `0 < (KM - e₀) ^ 2 + 4 * KS * e₀`, then at every `t` the pair
`linearSubstrate k₁ KS KM e₀ s₀`, `linearComplex k₁ KS KM e₀ s₀` has the derivatives
`k₁ (-e₀ s + KS c)` and `k₁ (e₀ s - KM c)`, where `s` and `c` are its values at `t`. -/
private lemma hasDerivAt_explicit {k₁ KS KM e₀ s₀ : ℝ} (hD : 0 < (KM - e₀) ^ 2 + 4 * KS * e₀)
    (t : ℝ) :
    HasDerivAt (linearSubstrate k₁ KS KM e₀ s₀)
        (k₁ * (-e₀ * linearSubstrate k₁ KS KM e₀ s₀ t + KS * linearComplex k₁ KS KM e₀ s₀ t)) t ∧
      HasDerivAt (linearComplex k₁ KS KM e₀ s₀)
        (k₁ * (e₀ * linearSubstrate k₁ KS KM e₀ s₀ t - KM * linearComplex k₁ KS KM e₀ s₀ t)) t := by
  set q := √((KM - e₀) ^ 2 + 4 * KS * e₀) with hqdef
  have hq : q ^ 2 = (KM - e₀) ^ 2 + 4 * KS * e₀ := Real.sq_sqrt hD.le
  have h₁ := (((hasDerivAt_id t).const_mul (slowRate k₁ KS KM e₀)).fun_neg).exp
  have h₂ := (((hasDerivAt_id t).const_mul (fastRate k₁ KS KM e₀)).fun_neg).exp
  simp only [id, mul_one] at h₁ h₂
  set E₁ := exp (-(slowRate k₁ KS KM e₀ * t)) with hE₁
  set E₂ := exp (-(fastRate k₁ KS KM e₀ * t)) with hE₂
  constructor
  · refine (((h₁.const_mul (KM - e₀ + q)).fun_add (h₂.const_mul (q - (KM - e₀)))).const_mul
      (s₀ / (2 * q))).congr_deriv ?_
    simp only [linearSubstrate, linearComplex]
    rw [← hqdef, ← hE₁, ← hE₂]
    simp only [slowRate, fastRate]
    rw [← hqdef]
    linear_combination (s₀ / (2 * q) * (k₁ / 2) * (E₁ - E₂)) * hq
  · refine (((h₁.const_mul (2 * e₀)).fun_sub (h₂.const_mul (2 * e₀))).const_mul
      (s₀ / (2 * q))).congr_deriv ?_
    simp only [linearSubstrate, linearComplex]
    rw [← hqdef, ← hE₁, ← hE₂]
    simp only [slowRate, fastRate]
    rw [← hqdef]
    ring

private lemma explicit_zero {k₁ KS KM e₀ s₀ : ℝ} (hD : 0 < (KM - e₀) ^ 2 + 4 * KS * e₀) :
    linearSubstrate k₁ KS KM e₀ s₀ 0 = s₀ ∧ linearComplex k₁ KS KM e₀ s₀ 0 = 0 := by
  have hq : √((KM - e₀) ^ 2 + 4 * KS * e₀) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  constructor
  · simp only [linearSubstrate, mul_zero, neg_zero, exp_zero, mul_one]
    generalize √((KM - e₀) ^ 2 + 4 * KS * e₀) = q at hq ⊢
    field_simp
    ring
  · simp [linearComplex]

private lemma slowRate_le_fastRate {k₁ KS KM e₀ : ℝ} (hk₁ : 0 ≤ k₁) :
    slowRate k₁ KS KM e₀ ≤ fastRate k₁ KS KM e₀ := by
  unfold slowRate fastRate
  have := Real.sqrt_nonneg ((KM - e₀) ^ 2 + 4 * KS * e₀)
  nlinarith

/-- For `0 ≤ k₁`, `0 ≤ e₀`, `0 ≤ s₀` and `0 ≤ t`, and any `KS`, `KM`,
`0 ≤ linearComplex k₁ KS KM e₀ s₀ t`. -/
private lemma linearComplex_nonneg {k₁ KS KM e₀ s₀ t : ℝ} (hk₁ : 0 ≤ k₁) (he₀ : 0 ≤ e₀)
    (hs₀ : 0 ≤ s₀) (ht : 0 ≤ t) : 0 ≤ linearComplex k₁ KS KM e₀ s₀ t := by
  unfold linearComplex
  have hle : exp (-(fastRate k₁ KS KM e₀ * t)) ≤ exp (-(slowRate k₁ KS KM e₀ * t)) :=
    exp_le_exp.2 (by nlinarith [slowRate_le_fastRate (KS := KS) (KM := KM) (e₀ := e₀) hk₁])
  have := Real.sqrt_nonneg ((KM - e₀) ^ 2 + 4 * KS * e₀)
  apply mul_nonneg (div_nonneg hs₀ (by positivity))
  nlinarith

/-- For `0 ≤ KS * e₀` and `0 ≤ s₀`, and any `k₁`, `KM` and `t`,
`0 ≤ linearSubstrate k₁ KS KM e₀ s₀ t`. -/
private lemma linearSubstrate_nonneg {k₁ KS KM e₀ s₀ t : ℝ} (hKS : 0 ≤ KS * e₀)
    (hs₀ : 0 ≤ s₀) : 0 ≤ linearSubstrate k₁ KS KM e₀ s₀ t := by
  unfold linearSubstrate
  have hq : |KM - e₀| ≤ √((KM - e₀) ^ 2 + 4 * KS * e₀) :=
    Real.abs_le_sqrt (by nlinarith)
  have h1 := neg_abs_le (KM - e₀)
  have h2 := le_abs_self (KM - e₀)
  apply mul_nonneg (div_nonneg hs₀ (by positivity))
  apply add_nonneg <;> apply mul_nonneg <;> first | linarith | positivity

/-! ### Positivity for cooperative linear inequalities -/

/-- If `x` and `y` have the derivatives `x' t` and `y' t` at every `t ≥ 0`, with `a x + b y ≤ x'`
and `c x + d y ≤ y'` there, where `0 ≤ b` and `0 ≤ c`, and if `0 ≤ x 0` and `0 ≤ y 0`, then
`0 ≤ x t` and `0 ≤ y t` for every `t ≥ 0`. -/
private lemma coop_nonneg {x y x' y' : ℝ → ℝ} {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t) (hy : ∀ t, 0 ≤ t → HasDerivAt y (y' t) t)
    (hx' : ∀ t, 0 ≤ t → a * x t + b * y t ≤ x' t) (hy' : ∀ t, 0 ≤ t → c * x t + d * y t ≤ y' t)
    (hx0 : 0 ≤ x 0) (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t ∧ 0 ≤ y t := by
  have key := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := t)
    (C := |a| + |b| + |c| + |d|) (fun _ => !![a, b; c, d]) (fun s => ![x s, y s])
    (fun s => ![x' s, y' s]) ?_ ?_ ?_ ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · exact ⟨by simpa using key 0, by simpa using key 1⟩
  · intro i
    fin_cases i
    · exact fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
    · exact fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  · intro s hs i
    fin_cases i
    · simpa using hx s hs.1.le
    · simpa using hy s hs.1.le
  · intro i
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  · intro s hs i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx' s hs.1.le
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy' s hs.1.le
  · intro s _ i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro s _ i
    fin_cases i <;> simp [Fin.sum_univ_two] <;>
      linarith [le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self d, abs_nonneg a,
        abs_nonneg b, abs_nonneg c, abs_nonneg d]

/-! ### The explicit solution solves the linear systems -/

private lemma isLinearSolution_of {k₁ kb k₂ e₀ s₀ KS KM : ℝ} (hKS : k₁ * KS = kb)
    (hKM : k₁ * KM = kb + k₂) (hD : 0 < (KM - e₀) ^ 2 + 4 * KS * e₀) :
    IsLinearSolution k₁ kb k₂ e₀ (linearSubstrate k₁ KS KM e₀ s₀)
      (linearComplex k₁ KS KM e₀ s₀) := by
  constructor
  · intro t _
    refine (hasDerivAt_explicit hD t).1.congr_deriv ?_
    simp only [substrateRate]
    linear_combination linearComplex k₁ KS KM e₀ s₀ t * hKS
  · intro t _
    refine (hasDerivAt_explicit hD t).2.congr_deriv ?_
    simp only [complexRate]
    linear_combination -(linearComplex k₁ KS KM e₀ s₀ t * hKM)

private lemma disc_pos {KS KM e₀ : ℝ} (hKS : 0 < KS) (he₀ : 0 < e₀) :
    0 < (KM - e₀) ^ 2 + 4 * KS * e₀ := by
  positivity

/-- **The explicit solution solves the pseudo-first-order system.** Let $k_1 > 0$, $k_{-1} > 0$,
$e_0 > 0$ and $k_2, s_0 \in \mathbb{R}$, and put $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$.
With $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$, $r_{1,2} = \frac{k_1}{2}(K_M + e_0 \mp q)$,
$s^*(t) = \frac{s_0}{2q}\bigl((K_M - e_0 + q) e^{-r_1 t} + (q - (K_M - e_0)) e^{-r_2 t}\bigr)$ and
$c^*(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$, the pair $(s^*, c^*)$
satisfies $\dot s^* = -k_1 e_0 s^* + k_{-1} c^*$ and $\dot c^* = k_1 e_0 s^* - (k_{-1} + k_2) c^*$
for $t \ge 0$, with $s^*(0) = s_0$ and $c^*(0) = 0$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Lemma 2, p. 5;
(7) and Proposition 2(a), p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated
there for positive $k_1, k_{-1}, k_2, e_0, s_0$ (not read; unverified); the other values of $k_2$
and $s_0$ are derived here. -/
theorem isLinearSolution_explicit {k₁ kb k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (he₀ : 0 < e₀)
    (s₀ : ℝ) :
    IsLinearSolution k₁ kb k₂ e₀ (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀)
        (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀) ∧
      linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = s₀ ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = 0 := by
  have hD := disc_pos (KM := michaelisConstant k₁ kb k₂) (div_pos hkb hk₁) he₀
  refine ⟨isLinearSolution_of ?_ ?_ hD, explicit_zero hD⟩
  · field_simp
  · unfold michaelisConstant; field_simp

/-- **The comparison systems at low substrate.** Let $k_1 > 0$, $k_{-1} > 0$, $e_0 > 0$, $s_0 \ge 0$
and $k_2 \in \mathbb{R}$, and put $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$. For constants
$\kappa_S, \kappa_M$ let $(s^\dagger, c^\dagger)$ be the pair with $d = \kappa_M - e_0$,
$q = \sqrt{d^2 + 4 \kappa_S e_0}$, $r_{1,2} = \frac{k_1}{2}(\kappa_M + e_0 \mp q)$,
$s^\dagger(t) = \frac{s_0}{2q}\bigl((d + q) e^{-r_1 t} + (q - d) e^{-r_2 t}\bigr)$ and
$c^\dagger(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$. With
$(\kappa_S, \kappa_M) = (K_S, K_M + s_0)$ (the lower pair $(s_{\mathrm{low}}, c_{\mathrm{low}})$),
for $t \ge 0$, $\dot s_{\mathrm{low}} = -k_1 e_0 s_{\mathrm{low}} + k_{-1} c_{\mathrm{low}}$ and
$\dot c_{\mathrm{low}} = k_1 e_0 s_{\mathrm{low}} - (k_1 s_0 + k_{-1} + k_2) c_{\mathrm{low}}$. With
$(\kappa_S, \kappa_M) = (K_S + s_0, K_M)$ (the upper pair $(s_{\mathrm{up}}, c_{\mathrm{up}})$), for
$t \ge 0$, $\dot s_{\mathrm{up}} = -k_1 e_0 s_{\mathrm{up}} + (k_1 s_0 + k_{-1}) c_{\mathrm{up}}$
and $\dot c_{\mathrm{up}} = k_1 e_0 s_{\mathrm{up}} - (k_{-1} + k_2) c_{\mathrm{up}}$. Both pairs
start at $(s_0, 0)$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Lemma 1(b),
(c), p. 4; Proposition 2(b), (c), p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is
stated there for positive $k_1, k_{-1}, k_2, e_0, s_0$ (not read; unverified); the other values of
$k_2$, and $s_0 = 0$, are derived here. -/
theorem isLinearSolution_low_up {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (he₀ : 0 < e₀)
    (hs₀ : 0 ≤ s₀) :
    (IsLinearSolution k₁ kb (k₂ + k₁ * s₀) e₀
        (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀)
        (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀) ∧
      linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ 0 = s₀ ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ 0 = 0) ∧
    (IsLinearSolution k₁ (kb + k₁ * s₀) (k₂ - k₁ * s₀) e₀
        (linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀)
        (linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀) ∧
      linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = s₀ ∧
      linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = 0) := by
  have hKS := div_pos hkb hk₁
  have hDl := disc_pos (KM := michaelisConstant k₁ kb k₂ + s₀) hKS he₀
  have hDu := disc_pos (KM := michaelisConstant k₁ kb k₂) (add_pos_of_pos_of_nonneg hKS hs₀) he₀
  refine ⟨⟨isLinearSolution_of ?_ ?_ hDl, explicit_zero hDl⟩,
    ⟨isLinearSolution_of ?_ ?_ hDu, explicit_zero hDu⟩⟩
  · field_simp
  · unfold michaelisConstant; field_simp; ring
  · field_simp
  · unfold michaelisConstant; field_simp; ring

/-- For `0 ≤ k₁`, `0 ≤ kb` and `0 ≤ e₀`, two solutions of the linear system with the same values at
`t = 0` agree at every `t ≥ 0`. -/
private lemma IsLinearSolution.eq_of_initial {k₁ kb k₂ e₀ : ℝ} {s c s' c' : ℝ → ℝ}
    (h : IsLinearSolution k₁ kb k₂ e₀ s c) (h' : IsLinearSolution k₁ kb k₂ e₀ s' c')
    (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (he₀ : 0 ≤ e₀) (hs : s 0 = s' 0) (hc : c 0 = c' 0) {t : ℝ}
    (ht : 0 ≤ t) : s t = s' t ∧ c t = c' t := by
  have hb := mul_nonneg hk₁ he₀
  have h₁ := coop_nonneg (x := fun t => s t - s' t) (y := fun t => c t - c' t)
    (a := -(k₁ * e₀)) (b := kb) (c := k₁ * e₀) (d := -(kb + k₂)) hkb hb
    (fun t ht => (h.hasDerivAt_substrate t ht).fun_sub (h'.hasDerivAt_substrate t ht))
    (fun t ht => (h.hasDerivAt_complex t ht).fun_sub (h'.hasDerivAt_complex t ht))
    (fun t _ => by simp only [substrateRate]; nlinarith)
    (fun t _ => by simp only [complexRate]; nlinarith)
    (by simp [hs]) (by simp [hc]) ht
  have h₂ := coop_nonneg (x := fun t => s' t - s t) (y := fun t => c' t - c t)
    (a := -(k₁ * e₀)) (b := kb) (c := k₁ * e₀) (d := -(kb + k₂)) hkb hb
    (fun t ht => (h'.hasDerivAt_substrate t ht).fun_sub (h.hasDerivAt_substrate t ht))
    (fun t ht => (h'.hasDerivAt_complex t ht).fun_sub (h.hasDerivAt_complex t ht))
    (fun t _ => by simp only [substrateRate]; nlinarith)
    (fun t _ => by simp only [complexRate]; nlinarith)
    (by simp [hs]) (by simp [hc]) ht
  exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

/-- **The solution of the pseudo-first-order system from $(s_0, 0)$ is the explicit one.** Let
$k_1 > 0$, $k_{-1} > 0$, $e_0 > 0$ and $k_2, s_0 \in \mathbb{R}$, and put $K_S = k_{-1}/k_1$ and
$K_M = (k_{-1} + k_2)/k_1$. If $(s, c)$ satisfies $\dot s = -k_1 e_0 s + k_{-1} c$ and
$\dot c = k_1 e_0 s - (k_{-1} + k_2) c$ for $t \ge 0$, with $s(0) = s_0$ and $c(0) = 0$, then
$s(t) = s^*(t)$ and $c(t) = c^*(t)$ for $t \ge 0$, where $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$,
$r_{1,2} = \frac{k_1}{2}(K_M + e_0 \mp q)$,
$s^*(t) = \frac{s_0}{2q}\bigl((K_M - e_0 + q) e^{-r_1 t} + (q - (K_M - e_0)) e^{-r_2 t}\bigr)$ and
$c^*(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Lemma 2, p. 5;
(7) and Proposition 2(a), p. 7)][eilertsen2024lowsubstrate] (not read; unverified), which is stated
there for positive $k_1, k_{-1}, k_2, e_0, s_0$ (not read; unverified); the other values of $k_2$
and $s_0$ are derived here. -/
theorem IsLinearSolution.eq_explicit {k₁ kb k₂ e₀ s₀ : ℝ} {s c : ℝ → ℝ}
    (h : IsLinearSolution k₁ kb k₂ e₀ s c) (hk₁ : 0 < k₁) (hkb : 0 < kb) (he₀ : 0 < e₀)
    (hs : s 0 = s₀) (hc : c 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    s t = linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      c t = linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t := by
  obtain ⟨hlin, h0, h0'⟩ := isLinearSolution_explicit (k₂ := k₂) hk₁ hkb he₀ s₀
  exact h.eq_of_initial hlin hk₁.le hkb.le he₀.le (hs.trans h0.symm) (hc.trans h0'.symm) ht

/-! ### Comparison with the Michaelis–Menten system -/

/-- For `0 < k₁`, `0 ≤ kb`, `0 < k₂`, `0 ≤ e₀` and `0 < s₀`, a Michaelis–Menten solution with
`s 0 = s₀`, `c 0 = 0` and `e 0 = e₀` satisfies `0 ≤ s t`, `0 ≤ c t`, `s t ≤ s₀` and `e t = e₀ - c t`
at every `t ≥ 0`. -/
private lemma mm_region {k₁ kb k₂ e₀ s₀ : ℝ} {s c e p : ℝ → ℝ}
    (h : IsSolution k₁ kb k₂ s c e p) (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂)
    (he₀ : 0 ≤ e₀) (hs₀ : 0 < s₀) (hs : s 0 = s₀) (hc : c 0 = 0) (he : e 0 = e₀) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ s t ∧ 0 ≤ c t ∧ s t ≤ s₀ ∧ e t = e₀ - c t := by
  have hs0 : 0 < s 0 := hs ▸ hs₀
  have hc0 : 0 ≤ c 0 := by rw [hc]
  have he0 : 0 ≤ e 0 := he ▸ he₀
  refine ⟨(h.substrate_pos hk₁ hkb hk₂ hs0 hc0 he0 ht).le,
    h.complex_nonneg hk₁ hkb hk₂ hs0 hc0 he0 ht, ?_, ?_⟩
  · simpa [hs, hc] using h.substrate_le hk₁ hkb hk₂ hs0 hc0 he0 ht
  · have := h.enzyme_conservation ht
    rw [he, hc] at this
    linarith

/-- For `0 < k₁`, `0 < kb`, `0 < e₀`, `0 ≤ s₀` and any `k₂`, with `KS = kb / k₁` and
`KM = michaelisConstant k₁ kb k₂`, the pairs `(s*, c*)`, `(s_low, c_low)` and `(s_up, c_up)` given
by `linearSubstrate` and `linearComplex` at `(KS, KM)`, `(KS, KM + s₀)` and `(KS + s₀, KM)` satisfy
`s_low ≤ s* ≤ s_up` and `c_low ≤ c* ≤ c_up` at every `t ≥ 0`. -/
private lemma explicit_between {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (he₀ : 0 < e₀)
    (hs₀ : 0 ≤ s₀) {t : ℝ} (ht : 0 ≤ t) :
    linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
        linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
        linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
        linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
        linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t := by
  obtain ⟨⟨hL, hL0, hL0'⟩, ⟨hU, hU0, hU0'⟩⟩ := isLinearSolution_low_up (k₂ := k₂) hk₁ hkb he₀ hs₀
  obtain ⟨hS, hS0, hS0'⟩ := isLinearSolution_explicit (k₂ := k₂) hk₁ hkb he₀ s₀
  set KS := kb / k₁
  set KM := michaelisConstant k₁ kb k₂
  have hcS : ∀ t, 0 ≤ t → 0 ≤ linearComplex k₁ KS KM e₀ s₀ t :=
    fun t ht => linearComplex_nonneg hk₁.le he₀.le hs₀ ht
  have hb := mul_nonneg hk₁.le he₀.le
  have h₁ := coop_nonneg
    (x := fun t => linearSubstrate k₁ KS KM e₀ s₀ t - linearSubstrate k₁ KS (KM + s₀) e₀ s₀ t)
    (y := fun t => linearComplex k₁ KS KM e₀ s₀ t - linearComplex k₁ KS (KM + s₀) e₀ s₀ t)
    (a := -(k₁ * e₀)) (b := kb) (c := k₁ * e₀) (d := -(kb + k₂ + k₁ * s₀)) hkb.le hb
    (fun t ht => (hS.hasDerivAt_substrate t ht).fun_sub (hL.hasDerivAt_substrate t ht))
    (fun t ht => (hS.hasDerivAt_complex t ht).fun_sub (hL.hasDerivAt_complex t ht))
    (fun t _ => by simp only [substrateRate]; nlinarith)
    (fun t ht => by
      simp only [complexRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hs₀) (hcS t ht)])
    (by simp [hS0, hL0]) (by simp [hS0', hL0']) ht
  have h₂ := coop_nonneg
    (x := fun t => linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t - linearSubstrate k₁ KS KM e₀ s₀ t)
    (y := fun t => linearComplex k₁ (KS + s₀) KM e₀ s₀ t - linearComplex k₁ KS KM e₀ s₀ t)
    (a := -(k₁ * e₀)) (b := kb + k₁ * s₀) (c := k₁ * e₀) (d := -(kb + k₂)) (by positivity) hb
    (fun t ht => (hU.hasDerivAt_substrate t ht).fun_sub (hS.hasDerivAt_substrate t ht))
    (fun t ht => (hU.hasDerivAt_complex t ht).fun_sub (hS.hasDerivAt_complex t ht))
    (fun t ht => by
      simp only [substrateRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hs₀) (hcS t ht)])
    (fun t _ => by simp only [complexRate]; nlinarith)
    (by simp [hS0, hU0]) (by simp [hS0', hU0']) ht
  exact ⟨by linarith [h₁.1], by linarith [h₂.1], by linarith [h₁.2], by linarith [h₂.2]⟩

/-- For `k₁, kb, k₂, e₀, s₀ > 0`, a Michaelis–Menten solution with `s 0 = s₀`, `c 0 = 0` and
`e 0 = e₀` satisfies `s_low ≤ s ≤ s_up` and `c_low ≤ c ≤ c_up` at every `t ≥ 0`, with the lower and
upper pairs of `explicit_between`. -/
private lemma mm_between {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) (hs₀ : 0 < s₀) {s c e p : ℝ → ℝ} (h : IsSolution k₁ kb k₂ s c e p)
    (hs : s 0 = s₀) (hc : c 0 = 0) (he : e 0 = e₀) {t : ℝ} (ht : 0 ≤ t) :
    linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ s t ∧
      s t ≤ linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ c t ∧
      c t ≤ linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t := by
  obtain ⟨⟨hL, hL0, hL0'⟩, ⟨hU, hU0, hU0'⟩⟩ := isLinearSolution_low_up (k₂ := k₂) hk₁ hkb he₀
    hs₀.le
  set KS := kb / k₁
  set KM := michaelisConstant k₁ kb k₂
  have hR := fun t (ht : 0 ≤ t) => mm_region h hk₁ hkb.le hk₂ he₀.le hs₀ hs hc he ht
  have hds : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e₀ - c t)) t :=
    fun t ht => (hR t ht).2.2.2 ▸ h.hasDerivAt_substrate t ht
  have hdc : ∀ t, 0 ≤ t → HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) (e₀ - c t)) t :=
    fun t ht => (hR t ht).2.2.2 ▸ h.hasDerivAt_complex t ht
  have hb := mul_nonneg hk₁.le he₀.le
  have h₁ := coop_nonneg
    (x := fun t => s t - linearSubstrate k₁ KS (KM + s₀) e₀ s₀ t)
    (y := fun t => c t - linearComplex k₁ KS (KM + s₀) e₀ s₀ t)
    (a := -(k₁ * e₀)) (b := kb) (c := k₁ * e₀) (d := -(kb + k₂ + k₁ * s₀)) hkb.le hb
    (fun t ht => (hds t ht).fun_sub (hL.hasDerivAt_substrate t ht))
    (fun t ht => (hdc t ht).fun_sub (hL.hasDerivAt_complex t ht))
    (fun t ht => by
      obtain ⟨hs1, hc1, -, -⟩ := hR t ht
      simp only [substrateRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hc1) hs1])
    (fun t ht => by
      obtain ⟨-, hc1, hs2, -⟩ := hR t ht
      simp only [complexRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hc1) (sub_nonneg.2 hs2)])
    (by simp [hs, hL0]) (by simp [hc, hL0']) ht
  have h₂ := coop_nonneg
    (x := fun t => linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t - s t)
    (y := fun t => linearComplex k₁ (KS + s₀) KM e₀ s₀ t - c t)
    (a := -(k₁ * e₀)) (b := kb + k₁ * s₀) (c := k₁ * e₀) (d := -(kb + k₂)) (by positivity) hb
    (fun t ht => (hU.hasDerivAt_substrate t ht).fun_sub (hds t ht))
    (fun t ht => (hU.hasDerivAt_complex t ht).fun_sub (hdc t ht))
    (fun t ht => by
      obtain ⟨-, hc1, hs2, -⟩ := hR t ht
      simp only [substrateRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hc1) (sub_nonneg.2 hs2)])
    (fun t ht => by
      obtain ⟨hs1, hc1, -, -⟩ := hR t ht
      simp only [complexRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le hc1) hs1])
    (by simp [hs, hU0]) (by simp [hc, hU0']) ht
  exact ⟨by linarith [h₁.1], by linarith [h₂.1], by linarith [h₁.2], by linarith [h₂.2]⟩

/-- For `0 < k₁`, `0 < kb`, `0 < e₀`, `0 ≤ s₀` and `k₁ s₀ ≤ k₂`, the upper pair of
`explicit_between` satisfies `s_up t + c_up t ≤ s₀` at every `t ≥ 0`. -/
private lemma up_sum_le {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (he₀ : 0 < e₀)
    (hs₀ : 0 ≤ s₀) (hsK : k₁ * s₀ ≤ k₂) {t : ℝ} (ht : 0 ≤ t) :
    linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t +
      linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤ s₀ := by
  obtain ⟨-, ⟨hU, hU0, hU0'⟩⟩ := isLinearSolution_low_up (k₂ := k₂) hk₁ hkb he₀ hs₀
  set KS := kb / k₁
  set KM := michaelisConstant k₁ kb k₂
  have hsU : ∀ t, 0 ≤ linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t := fun t =>
    linearSubstrate_nonneg (mul_nonneg (by positivity) he₀.le) hs₀
  have h := coop_nonneg
    (x := fun t => s₀ - linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t -
      linearComplex k₁ (KS + s₀) KM e₀ s₀ t)
    (y := fun t => linearComplex k₁ (KS + s₀) KM e₀ s₀ t)
    (a := 0) (b := k₂ - k₁ * s₀) (c := 0) (d := -(kb + k₂)) (by linarith) le_rfl
    (fun t ht => ((hasDerivAt_const t s₀).fun_sub (hU.hasDerivAt_substrate t ht)).fun_sub
      (hU.hasDerivAt_complex t ht))
    (fun t ht => hU.hasDerivAt_complex t ht)
    (fun t _ => by simp only [substrateRate, complexRate]; nlinarith)
    (fun t _ => by
      simp only [complexRate]
      nlinarith [mul_nonneg (mul_nonneg hk₁.le he₀.le) (hsU t)])
    (by simp [hU0, hU0']) (by simp [hU0']) ht
  linarith [h.1]

/-- For `k₁, kb, k₂, e₀ > 0`, `0 ≤ s₀` and `k₁ s₀ ≤ k₂`, the lower and upper pairs of
`explicit_between` satisfy `s_up t - s_low t ≤ (2 kb + k₂) / (e₀ k₂) · s₀²` and
`c_up t - c_low t ≤ 2 k₁ / k₂ · s₀²` at every `t ≥ 0`. -/
private lemma gap_le {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) (hs₀ : 0 ≤ s₀) (hsK : k₁ * s₀ ≤ k₂) {t : ℝ} (ht : 0 ≤ t) :
    linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t -
        linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
          (2 * kb + k₂) / (e₀ * k₂) * s₀ ^ 2 ∧
      linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t -
        linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
          2 * k₁ / k₂ * s₀ ^ 2 := by
  obtain ⟨⟨hL, hL0, hL0'⟩, ⟨hU, hU0, hU0'⟩⟩ := isLinearSolution_low_up (k₂ := k₂) hk₁ hkb he₀ hs₀
  have hbetw := fun t (ht : 0 ≤ t) => explicit_between (k₂ := k₂) hk₁ hkb he₀ hs₀ ht
  have hsum := fun t (ht : 0 ≤ t) => up_sum_le hk₁ hkb he₀ hs₀ hsK ht
  set KS := kb / k₁
  set KM := michaelisConstant k₁ kb k₂
  have hsU : ∀ t, 0 ≤ linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t := fun t =>
    linearSubstrate_nonneg (mul_nonneg (by positivity) he₀.le) hs₀
  have hcU : ∀ t, 0 ≤ t → linearComplex k₁ (KS + s₀) KM e₀ s₀ t ≤ s₀ := fun t ht => by
    linarith [hsum t ht, hsU t]
  have hcL : ∀ t, 0 ≤ t → linearComplex k₁ KS (KM + s₀) e₀ s₀ t ≤ s₀ := fun t ht => by
    linarith [hcU t ht, (hbetw t ht).2.2.1, (hbetw t ht).2.2.2]
  set A := (2 * kb + k₂) / (e₀ * k₂) * s₀ ^ 2 with hA
  set B := 2 * k₁ / k₂ * s₀ ^ 2 with hB
  have hA1 : k₁ * e₀ * A - kb * B = k₁ * s₀ ^ 2 := by
    rw [hA, hB]; field_simp; ring
  have hB1 : (kb + k₂) * B - k₁ * e₀ * A = k₁ * s₀ ^ 2 := by
    rw [hA, hB]; field_simp; ring
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have h := coop_nonneg
    (x := fun t => A - (linearSubstrate k₁ (KS + s₀) KM e₀ s₀ t -
      linearSubstrate k₁ KS (KM + s₀) e₀ s₀ t))
    (y := fun t => B - (linearComplex k₁ (KS + s₀) KM e₀ s₀ t -
      linearComplex k₁ KS (KM + s₀) e₀ s₀ t))
    (a := -(k₁ * e₀)) (b := kb) (c := k₁ * e₀) (d := -(kb + k₂)) hkb.le
    (mul_nonneg hk₁.le he₀.le)
    (fun t ht => (hasDerivAt_const t A).fun_sub
      ((hU.hasDerivAt_substrate t ht).fun_sub (hL.hasDerivAt_substrate t ht)))
    (fun t ht => (hasDerivAt_const t B).fun_sub
      ((hU.hasDerivAt_complex t ht).fun_sub (hL.hasDerivAt_complex t ht)))
    (fun t ht => by
      simp only [substrateRate]
      nlinarith [mul_le_mul_of_nonneg_left (hcU t ht) (mul_nonneg hk₁.le hs₀)])
    (fun t ht => by
      simp only [complexRate]
      nlinarith [mul_le_mul_of_nonneg_left (hcL t ht) (mul_nonneg hk₁.le hs₀)])
    (by simp [hU0, hL0, hA0]) (by simp [hU0', hL0', hB0]) ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Sandwich bounds at low substrate.** Let $k_1, k_{-1}, k_2, e_0, s_0 > 0$, put
$K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$, and for constants $\kappa_S, \kappa_M$ let
$(s^\dagger, c^\dagger)$ be the pair with $d = \kappa_M - e_0$, $q = \sqrt{d^2 + 4 \kappa_S e_0}$,
$r_{1,2} = \frac{k_1}{2}(\kappa_M + e_0 \mp q)$,
$s^\dagger(t) = \frac{s_0}{2q}\bigl((d + q) e^{-r_1 t} + (q - d) e^{-r_2 t}\bigr)$ and
$c^\dagger(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$; let $(s^*, c^*)$,
$(s_{\mathrm{low}}, c_{\mathrm{low}})$ and $(s_{\mathrm{up}}, c_{\mathrm{up}})$ be the pairs for
$(\kappa_S, \kappa_M)$ equal to $(K_S, K_M)$, $(K_S, K_M + s_0)$ and $(K_S + s_0, K_M)$. Let
$(s, c, e, p)$ solve the Michaelis–Menten system $\dot s = -k_1 e s + k_{-1} c$,
$\dot c = k_1 e s - (k_{-1} + k_2) c$, $\dot e = -\dot c$, $\dot p = k_2 c$ for $t \ge 0$, with
$s(0) = s_0$, $c(0) = 0$, $e(0) = e_0$. Then for all $t \ge 0$,
$s_{\mathrm{low}} \le s \le s_{\mathrm{up}}$, $s_{\mathrm{low}} \le s^* \le s_{\mathrm{up}}$,
$c_{\mathrm{low}} \le c \le c_{\mathrm{up}}$ and $c_{\mathrm{low}} \le c^* \le c_{\mathrm{up}}$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Lemma 1(b),
(c), p. 4; Proposition 2(b)–(d), p. 7)][eilertsen2024lowsubstrate] (not read; unverified), where
Lemma 1 bounds $s$ and $c$ with no condition on $s_0$ and Proposition 2(d) states all eight
inequalities for $s_0 < K$ with $K = k_2/k_1$ (not read; unverified); the bounds on $s^*$ and $c^*$
for $s_0 \ge K$ are derived here. -/
theorem sandwich {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hs₀ : 0 < s₀) {s c e p : ℝ → ℝ} (h : IsSolution k₁ kb k₂ s c e p) (hs : s 0 = s₀)
    (hc : c 0 = 0) (he : e 0 = e₀) {t : ℝ} (ht : 0 ≤ t) :
    (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ s t ∧
      s t ≤ linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
    (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
        linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
        linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
    (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ c t ∧
      c t ≤ linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
    (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
        linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
      linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
        linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mm_between hk₁ hkb hk₂ he₀ hs₀ h hs hc he ht
  obtain ⟨h₅, h₆, h₇, h₈⟩ := explicit_between (k₂ := k₂) hk₁ hkb he₀ hs₀.le ht
  exact ⟨⟨h₁, h₂⟩, ⟨h₅, h₆⟩, ⟨h₃, h₄⟩, ⟨h₇, h₈⟩⟩

/-- **Explicit second-order error of the pseudo-first-order approximation.** Let
$k_1, k_{-1}, k_2, e_0, s_0 > 0$ with $s_0 \le K = k_2/k_1$, put $K_S = k_{-1}/k_1$ and
$K_M = (k_{-1} + k_2)/k_1$, and let $(s^*, c^*)$ be given by $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$,
$r_{1,2} = \frac{k_1}{2}(K_M + e_0 \mp q)$,
$s^*(t) = \frac{s_0}{2q}\bigl((K_M - e_0 + q) e^{-r_1 t} + (q - (K_M - e_0)) e^{-r_2 t}\bigr)$ and
$c^*(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$. If $(s, c, e, p)$ solves
the Michaelis–Menten system $\dot s = -k_1 e s + k_{-1} c$, $\dot c = k_1 e s - (k_{-1} + k_2) c$,
$\dot e = -\dot c$, $\dot p = k_2 c$ for $t \ge 0$, with $s(0) = s_0$, $c(0) = 0$, $e(0) = e_0$,
then for all $t \ge 0$
$|s(t) - s^*(t)| \le \frac{2 k_{-1} + k_2}{e_0 k_2} s_0^2 = \frac{K_S + K_M}{e_0 K} s_0^2$ and
$|c(t) - c^*(t)| \le \frac{2 k_1}{k_2} s_0^2 = \frac{2}{K} s_0^2$.

Source: derived here. -/
theorem abs_sub_explicit_le {k₁ kb k₂ e₀ s₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) (hs₀ : 0 < s₀) (hsK : s₀ ≤ k₂ / k₁) {s c e p : ℝ → ℝ}
    (h : IsSolution k₁ kb k₂ s c e p) (hs : s 0 = s₀) (hc : c 0 = 0) (he : e 0 = e₀) {t : ℝ}
    (ht : 0 ≤ t) :
    |s t - linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t| ≤
        (2 * kb + k₂) / (e₀ * k₂) * s₀ ^ 2 ∧
      |c t - linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t| ≤
        2 * k₁ / k₂ * s₀ ^ 2 := by
  have hsK' : k₁ * s₀ ≤ k₂ := by rwa [le_div_iff₀ hk₁, mul_comm] at hsK
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩, ⟨h₇, h₈⟩⟩ := sandwich hk₁ hkb hk₂ he₀ hs₀ h hs hc he ht
  obtain ⟨g₁, g₂⟩ := gap_le hk₁ hkb hk₂ he₀ hs₀.le hsK' ht
  exact ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩

/-- **Uniform error of the pseudo-first-order approximation.** Let $M \subseteq \mathbb{R}^4$ be
compact, with all four coordinates of each of its points positive; its points are parameter vectors
$\pi = (e_0, k_1, k_{-1}, k_2)$. Let $K^*$ be the infimum of $k_2/k_1$ over $M$, which is its
minimum when $M$ is nonempty; when $M$ is empty, $K^*$ is read as $0$ and the statement holds
vacuously. For $\pi \in M$ and $s_0 > 0$ put $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$, and
let $(s^*, c^*)$ be given by $q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$,
$r_{1,2} = \frac{k_1}{2}(K_M + e_0 \mp q)$,
$s^*(t) = \frac{s_0}{2q}\bigl((K_M - e_0 + q) e^{-r_1 t} + (q - (K_M - e_0)) e^{-r_2 t}\bigr)$ and
$c^*(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$. Then there is a constant
$C$ such that for every $\pi \in M$, every $s_0$ with $0 < s_0 \le K^*/2$ and every solution
$(s, c, e, p)$ of the Michaelis–Menten system $\dot s = -k_1 e s + k_{-1} c$,
$\dot c = k_1 e s - (k_{-1} + k_2) c$, $\dot e = -\dot c$, $\dot p = k_2 c$ for $t \ge 0$, with
$s(0) = s_0$, $c(0) = 0$, $e(0) = e_0$, for all $t \ge 0$
$\bigl|\frac{s(t) - s^*(t)}{s_0}\bigr| \le C s_0$ and
$\bigl|\frac{c(t) - c^*(t)}{s_0}\bigr| \le C s_0$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Proposition
2(e), p. 7)][eilertsen2024lowsubstrate] (not read; unverified). -/
theorem exists_uniform_error (M : Set (Fin 4 → ℝ)) (hM : IsCompact M)
    (hpos : ∀ π ∈ M, ∀ i, 0 < π i) :
    ∃ C : ℝ, ∀ π ∈ M, ∀ s₀ : ℝ, 0 < s₀ →
      s₀ ≤ sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' M) / 2 →
      ∀ s c e p : ℝ → ℝ, IsSolution (π 1) (π 2) (π 3) s c e p → s 0 = s₀ → c 0 = 0 →
        e 0 = π 0 → ∀ t, 0 ≤ t →
          |(s t - linearSubstrate (π 1) (π 2 / π 1) (michaelisConstant (π 1) (π 2) (π 3)) (π 0)
              s₀ t) / s₀| ≤ C * s₀ ∧
          |(c t - linearComplex (π 1) (π 2 / π 1) (michaelisConstant (π 1) (π 2) (π 3)) (π 0)
              s₀ t) / s₀| ≤ C * s₀ := by
  set f : (Fin 4 → ℝ) → ℝ := fun π => (2 * π 2 + π 3) / (π 0 * π 3) + 2 * π 1 / π 3
  have hf : ContinuousOn f M := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun π hπ => ?_
      exact (mul_pos (hpos π hπ 0) (hpos π hπ 3)).ne'
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun π hπ => (hpos π hπ 3).ne'
  obtain ⟨C, hC⟩ := hM.bddAbove_image hf
  refine ⟨C, fun π hπ s₀ hs₀ hsK s c e p h hs hc he t ht => ?_⟩
  have hp := hpos π hπ
  have hfC : f π ≤ C := hC (mem_image_of_mem f hπ)
  have hK : sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' M) ≤ π 3 / π 1 :=
    csInf_le ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact (div_pos (hpos σ hσ 3) (hpos σ hσ 1)).le⟩
      (mem_image_of_mem _ hπ)
  have hsK : s₀ ≤ π 3 / π 1 := by
    have := div_pos (hp 3) (hp 1)
    linarith
  obtain ⟨h₁, h₂⟩ := abs_sub_explicit_le (hp 1) (hp 2) (hp 3) (hp 0) hs₀ hsK h hs hc he ht
  have hs2 : 0 ≤ s₀ ^ 2 := sq_nonneg s₀
  have hq₁ : 0 < (2 * π 2 + π 3) / (π 0 * π 3) :=
    div_pos (by linarith [hp 2, hp 3]) (mul_pos (hp 0) (hp 3))
  have hq₂ : 0 < 2 * π 1 / π 3 := div_pos (by linarith [hp 1]) (hp 3)
  have hf₁ : (2 * π 2 + π 3) / (π 0 * π 3) ≤ C := by simp only [f] at hfC; linarith
  have hf₂ : 2 * π 1 / π 3 ≤ C := by simp only [f] at hfC; linarith
  rw [abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀, abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hf₁ hs2]
  · nlinarith [mul_le_mul_of_nonneg_right hf₂ hs2]

/-! ### Separated timescales in the pseudo-first-order system -/

/-- For `k₁, kb, k₂, e₀ > 0`, with `KS = kb / k₁`, `K = k₂ / k₁`, `KM = michaelisConstant k₁ kb k₂`,
`P = KM + e₀`, `x = 4 K e₀ / P²` and `q = √((KM - e₀)² + 4 KS e₀)`: `P (1 - x) (1 + x / 2) ≤ q` and
`q ≤ P (1 - x / 2)`. -/
private lemma sqrt_disc_bounds {k₁ kb k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) :
    (michaelisConstant k₁ kb k₂ + e₀) * (1 - 4 * (k₂ / k₁) * e₀ /
        (michaelisConstant k₁ kb k₂ + e₀) ^ 2) *
        (1 + 4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 / 2) ≤
      √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀) ∧
    √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀) ≤
      (michaelisConstant k₁ kb k₂ + e₀) *
        (1 - 4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 / 2) := by
  have hKS : 0 < kb / k₁ := div_pos hkb hk₁
  have hK : 0 < k₂ / k₁ := div_pos hk₂ hk₁
  have hKM : michaelisConstant k₁ kb k₂ = kb / k₁ + k₂ / k₁ := by
    unfold michaelisConstant; field_simp
  set KS := kb / k₁
  set K := k₂ / k₁
  set KM := michaelisConstant k₁ kb k₂
  set P := KM + e₀ with hP
  have hP0 : 0 < P := by rw [hP, hKM]; positivity
  set x := 4 * K * e₀ / P ^ 2 with hx
  have hxP : x * P ^ 2 = 4 * K * e₀ := by rw [hx]; field_simp
  have hD : (KM - e₀) ^ 2 + 4 * KS * e₀ = P ^ 2 * (1 - x) := by
    rw [show P ^ 2 * (1 - x) = P ^ 2 - x * P ^ 2 by ring, hxP, hP, hKM]; ring
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    have : 0 < (KM - e₀) ^ 2 + 4 * KS * e₀ := disc_pos hKS he₀
    nlinarith
  rw [hD]
  have h1 : 0 ≤ 1 - x := by linarith
  have h3 : 0 ≤ P ^ 2 * (1 - x) := mul_nonneg (sq_nonneg P) h1
  constructor
  · rw [Real.le_sqrt (mul_nonneg (mul_nonneg hP0.le h1) (by linarith)) h3]
    have h2 : 0 ≤ 3 * x ^ 2 + x ^ 3 := by positivity
    have : (P * (1 - x) * (1 + x / 2)) ^ 2 = P ^ 2 * (1 - x) * (1 - (3 * x ^ 2 + x ^ 3) / 4) := by
      ring
    rw [this]
    nlinarith [mul_nonneg h3 h2]
  · rw [Real.sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (P * x)]

/-- **Real distinct positive rates of the pseudo-first-order system.** Let
$k_1, k_{-1}, k_2, e_0 > 0$, put $K_S = k_{-1}/k_1$ and $K_M = (k_{-1} + k_2)/k_1$, and let
$r_{1,2} = \frac{k_1}{2}\bigl((K_M + e_0) \mp \sqrt{(K_M - e_0)^2 + 4 K_S e_0}\bigr)$. Then
$0 < r_1 < r_2$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (§1, p. 3; (9),
p. 9)][eilertsen2024lowsubstrate] (not read; unverified), which states that both eigenvalues
$-r_1, -r_2$ of the matrix of the linear system are real and negative (not read; unverified);
$r_1 < r_2$ is derived here. -/
theorem slowRate_pos_lt_fastRate {k₁ kb k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) :
    0 < slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ ∧
      slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ <
        fastRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ := by
  obtain ⟨-, hup⟩ := sqrt_disc_bounds hk₁ hkb hk₂ he₀
  have hq := Real.sqrt_pos.2 (disc_pos (KM := michaelisConstant k₁ kb k₂) (div_pos hkb hk₁) he₀)
  have hKM : 0 < michaelisConstant k₁ kb k₂ := by unfold michaelisConstant; positivity
  have hx : 0 < 4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 := by positivity
  unfold slowRate fastRate
  constructor
  · apply mul_pos (by positivity)
    nlinarith [mul_pos (add_pos hKM he₀) hx]
  · nlinarith

/-- If `r ≤ r'`, `0 ≤ ε`, `r' ≤ (1 + ε) r` and `0 ≤ t`, then
`|exp (-(r' * t)) - exp (-(r * t))| ≤ ε`. -/
private lemma abs_exp_sub_exp_le {r r' ε t : ℝ} (hr' : r ≤ r') (hε0 : 0 ≤ ε)
    (hε : r' ≤ (1 + ε) * r) (ht : 0 ≤ t) : |exp (-(r' * t)) - exp (-(r * t))| ≤ ε := by
  have hz : 0 ≤ (r' - r) * t := mul_nonneg (by linarith) ht
  have hzε : (r' - r) * t ≤ ε * (r * t) := by nlinarith
  have hsplit : exp (-(r' * t)) = exp (-(r * t)) * exp (-((r' - r) * t)) := by
    rw [← exp_add]; ring_nf
  have h1 : 1 - (r' - r) * t ≤ exp (-((r' - r) * t)) := one_sub_le_exp_neg _
  have h2 : exp (-((r' - r) * t)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 : r * t * exp (-(r * t)) ≤ 1 :=
    (mul_exp_neg_le_exp_neg_one _).trans (exp_le_one_iff.2 (by norm_num))
  have hE := exp_pos (-(r * t))
  have h6 : exp (-(r * t)) * (1 - exp (-((r' - r) * t))) ≤ exp (-(r * t)) * ((r' - r) * t) :=
    mul_le_mul_of_nonneg_left (by linarith) hE.le
  have h7 := mul_le_mul_of_nonneg_left hzε hE.le
  have h8 := mul_le_mul_of_nonneg_left h3 hε0
  have h9 : 0 ≤ exp (-(r * t)) * (1 - exp (-((r' - r) * t))) := mul_nonneg hE.le (by linarith)
  rw [abs_sub_comm, hsplit, abs_of_nonneg (by linarith)]
  nlinarith

/-- **Timescale separation within the pseudo-first-order system.** Let $k_1, k_{-1}, k_2, e_0 > 0$,
put $K_S = k_{-1}/k_1$, $K_M = (k_{-1} + k_2)/k_1$ and $K = k_2/k_1$, let
$q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$, let $r_1 = \frac{k_1}{2}(K_M + e_0 - q)$ be the slow rate,
and let $\varepsilon = \frac{4 K e_0}{(K_M + e_0)^2}$, $\hat r = \frac{k_2 e_0}{K_M + e_0}$,
$v_1 = (K_M - e_0 + q, 2 e_0)$ and $\hat v_1 = \bigl(K_M - \frac{K e_0}{K_M + e_0}, e_0\bigr)$. Then
$\hat r \le r_1 \le (1 + \varepsilon) \hat r$. The matrix
$\begin{pmatrix} -k_1 e_0 & k_{-1} \\ k_1 e_0 & -(k_{-1} + k_2) \end{pmatrix}$ maps $v_1$ to
$-r_1 v_1$. Every pair $(s, c)$ with $\dot s = -k_1 e_0 s + k_{-1} c$ and
$\dot c = k_1 e_0 s - (k_{-1} + k_2) c$ for $t \ge 0$ whose initial value $(s(0), c(0))$ is a
multiple of $v_1$ satisfies, for all $t \ge 0$, $|s(t) - e^{-\hat r t} s(0)| \le \varepsilon |s(0)|$
and $|c(t) - e^{-\hat r t} c(0)| \le \varepsilon |c(0)|$. For every $x \in \mathbb{R}$ the function
$y(t) = e^{-\hat r t} x$ satisfies $\dot y = -\hat r y$, the reduced equation
$\frac{d}{dt}(s, c) = -\hat r (s, c)$ in one component. Finally, in the maximum norm on
$\mathbb{R}^2$, $\|v_1 - 2 \hat v_1\| \le \varepsilon^2 \|2 \hat v_1\|$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* ((10), p. 9;
Proposition 3 with (11)–(14), p. 10)][eilertsen2024lowsubstrate] (not read; unverified), where these
approximations are stated loosely, for $\varepsilon$ much smaller than $1$ (not read; unverified);
the explicit bounds are derived here. -/
theorem timescale_separation {k₁ kb k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) :
    (k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ≤
        slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ ∧
      slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ ≤
        (1 + 4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2) *
          (k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀))) ∧
    (substrateRate k₁ kb (michaelisConstant k₁ kb k₂ - e₀ +
          √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) (2 * e₀) e₀ =
        -slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ *
          (michaelisConstant k₁ kb k₂ - e₀ +
            √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) ∧
      complexRate k₁ kb k₂ (michaelisConstant k₁ kb k₂ - e₀ +
          √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) (2 * e₀) e₀ =
        -slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ * (2 * e₀)) ∧
    (∀ s c : ℝ → ℝ, IsLinearSolution k₁ kb k₂ e₀ s c → ∀ a : ℝ,
      s 0 = a * (michaelisConstant k₁ kb k₂ - e₀ +
        √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) →
      c 0 = a * (2 * e₀) → ∀ t, 0 ≤ t →
        |s t - exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * s 0| ≤
            4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 * |s 0| ∧
          |c t - exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * c 0| ≤
            4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 * |c 0|) ∧
    (∀ x t : ℝ, HasDerivAt (fun t => exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * x)
      (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀)) *
        (exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * x)) t) ∧
    ‖((michaelisConstant k₁ kb k₂ - e₀ +
          √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀), 2 * e₀) : ℝ × ℝ) -
        (2 : ℝ) • ((michaelisConstant k₁ kb k₂ -
          k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀), e₀) : ℝ × ℝ)‖ ≤
      (4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2) ^ 2 *
        ‖(2 : ℝ) • ((michaelisConstant k₁ kb k₂ -
          k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀), e₀) : ℝ × ℝ)‖ := by
  obtain ⟨hlo, hup⟩ := sqrt_disc_bounds hk₁ hkb hk₂ he₀
  have hKS : 0 < kb / k₁ := div_pos hkb hk₁
  have hK : 0 < k₂ / k₁ := div_pos hk₂ hk₁
  have hKM : michaelisConstant k₁ kb k₂ = kb / k₁ + k₂ / k₁ := by
    unfold michaelisConstant; field_simp
  have hD := disc_pos (KM := michaelisConstant k₁ kb k₂) hKS he₀
  have hkbK : k₁ * (kb / k₁) = kb := by field_simp
  have hk₂K : k₁ * (k₂ / k₁) = k₂ := by field_simp
  set KS := kb / k₁
  set K := k₂ / k₁
  set KM := michaelisConstant k₁ kb k₂
  set q := √((KM - e₀) ^ 2 + 4 * KS * e₀) with hqdef
  have hq : q ^ 2 = (KM - e₀) ^ 2 + 4 * KS * e₀ := Real.sq_sqrt hD.le
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set P := KM + e₀ with hP
  have hP0 : 0 < P := by rw [hP, hKM]; positivity
  set x := 4 * K * e₀ / P ^ 2 with hx
  have hxP : x * P ^ 2 = 4 * K * e₀ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  set r := k₂ * e₀ / P with hr
  have hrx : r = k₁ / 2 * (P * x / 2) := by
    rw [hr, hx, ← hk₂K]; field_simp; ring
  have hr0 : 0 ≤ r := by positivity
  have hr₁ : slowRate k₁ KS KM e₀ = k₁ / 2 * (P - q) := rfl
  have hk₁2 : 0 < k₁ / 2 := by positivity
  have hslow1 : r ≤ slowRate k₁ KS KM e₀ := by
    rw [hrx, hr₁]; exact mul_le_mul_of_nonneg_left (by nlinarith) hk₁2.le
  have hslow2 : slowRate k₁ KS KM e₀ ≤ (1 + x) * r := by
    rw [hrx, hr₁, show (1 + x) * (k₁ / 2 * (P * x / 2)) = k₁ / 2 * ((1 + x) * (P * x / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hk₁2.le
  have heig1 : substrateRate k₁ kb (KM - e₀ + q) (2 * e₀) e₀ =
      -slowRate k₁ KS KM e₀ * (KM - e₀ + q) := by
    rw [hr₁, hP]; simp only [substrateRate]
    linear_combination (-(k₁ / 2)) * hq - 2 * e₀ * hkbK
  have heig2 : complexRate k₁ kb k₂ (KM - e₀ + q) (2 * e₀) e₀ =
      -slowRate k₁ KS KM e₀ * (2 * e₀) := by
    have hkM : k₁ * KM = kb + k₂ := by rw [hKM, mul_add, hkbK, hk₂K]
    rw [hr₁, hP]; simp only [complexRate]
    linear_combination 2 * e₀ * hkM
  refine ⟨⟨hslow1, hslow2⟩, ⟨heig1, heig2⟩, ?_, fun x t => ?_, ?_⟩
  · intro s c hsc a hs0 hc0 t ht
    set r₁ := slowRate k₁ KS KM e₀
    have hexp : ∀ t, HasDerivAt (fun t => exp (-(r₁ * t))) (exp (-(r₁ * t)) * -r₁) t := by
      intro t
      have := (((hasDerivAt_id t).const_mul r₁).fun_neg).exp
      simpa using this
    have hlin : IsLinearSolution k₁ kb k₂ e₀ (fun t => exp (-(r₁ * t)) * s 0)
        (fun t => exp (-(r₁ * t)) * c 0) := by
      constructor
      · intro t _
        refine ((hexp t).mul_const (s 0)).congr_deriv ?_
        have := congrArg (fun z => a * exp (-(r₁ * t)) * z) heig1
        simp only [substrateRate] at this ⊢
        rw [hs0, hc0]
        linear_combination -this
      · intro t _
        refine ((hexp t).mul_const (c 0)).congr_deriv ?_
        have := congrArg (fun z => a * exp (-(r₁ * t)) * z) heig2
        simp only [complexRate] at this ⊢
        rw [hs0, hc0]
        linear_combination -this
    obtain ⟨hst, hct⟩ := hsc.eq_of_initial hlin hk₁.le hkb.le he₀.le (by simp) (by simp) ht
    have hb := abs_exp_sub_exp_le hslow1 hx0 hslow2 ht
    rw [hst, hct, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_right hb (abs_nonneg _),
      mul_le_mul_of_nonneg_right hb (abs_nonneg _)⟩
  · have h := ((((hasDerivAt_id t).const_mul r).fun_neg).exp).mul_const x
    simp only [id, mul_one] at h
    exact h.congr_deriv (by ring)
  · have hV : KM - K * e₀ / P = KM ^ 2 / P + KS * e₀ / P := by
      have hP0' : P ≠ 0 := hP0.ne'
      field_simp
      rw [hP, hKM]; ring
    have hKe : 2 * (K * e₀ / P) = P * x / 2 := by
      rw [hx]; field_simp; ring
    have hlow : P / 4 ≤ max (2 * |KM - K * e₀ / P|) (2 * e₀) / 2 := by
      rcases le_or_gt e₀ KM with h | h
      · have h1 : P / 4 ≤ KM ^ 2 / P := by
          rw [div_le_div_iff₀ (by norm_num) hP0]; nlinarith
        have h2 : 0 ≤ KS * e₀ / P := by positivity
        have h3 : KM - K * e₀ / P ≤ |KM - K * e₀ / P| := le_abs_self _
        have h4 := le_max_left (2 * |KM - K * e₀ / P|) (2 * e₀)
        linarith
      · have h4 := le_max_right (2 * |KM - K * e₀ / P|) (2 * e₀)
        linarith
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.norm_eq_abs]
    rw [show 2 * e₀ - 2 * e₀ = 0 by ring, abs_zero, abs_mul, abs_mul, abs_two,
      abs_of_pos he₀, max_eq_left (abs_nonneg _)]
    have hδ : KM - e₀ + q - 2 * (KM - K * e₀ / P) = q - P * (1 - x / 2) := by
      rw [hP]; linear_combination hKe
    rw [hδ, abs_le]
    set M := max (2 * |KM - K * e₀ / P|) (2 * e₀)
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hM : P / 2 ≤ M := by linarith [hlow]
    have hxM : x ^ 2 * (P / 2) ≤ x ^ 2 * M := mul_le_mul_of_nonneg_left hM hx2
    have hxP2 : 0 ≤ x ^ 2 * (P / 2) := mul_nonneg hx2 (by positivity)
    have hlo' : P * (1 - x) * (1 + x / 2) - P * (1 - x / 2) = -(x ^ 2 * (P / 2)) := by ring
    constructor
    · linarith
    · linarith

/-! ### All statements together -/

/-- **Pseudo-first-order approximation of Michaelis–Menten kinetics at low substrate.** For rate
constants $k_1, k_{-1}, k_2 > 0$, total enzyme $e_0 > 0$ and initial substrate $s_0 > 0$ put
$K_S = k_{-1}/k_1$, $K_M = (k_{-1} + k_2)/k_1$ and $K = k_2/k_1$; for constants $\kappa_S, \kappa_M$
let $(s^\dagger, c^\dagger)$ be the pair with $d = \kappa_M - e_0$,
$q = \sqrt{d^2 + 4 \kappa_S e_0}$, $r_{1,2} = \frac{k_1}{2}(\kappa_M + e_0 \mp q)$,
$s^\dagger(t) = \frac{s_0}{2q}\bigl((d + q) e^{-r_1 t} + (q - d) e^{-r_2 t}\bigr)$ and
$c^\dagger(t) = \frac{s_0}{2q}\bigl(2 e_0 e^{-r_1 t} - 2 e_0 e^{-r_2 t}\bigr)$, and call
$(s^*, c^*)$, $(s_{\mathrm{low}}, c_{\mathrm{low}})$ and $(s_{\mathrm{up}}, c_{\mathrm{up}})$ the
pairs for $(\kappa_S, \kappa_M)$ equal to $(K_S, K_M)$, $(K_S, K_M + s_0)$ and $(K_S + s_0, K_M)$.
The linear system is $\dot s = -k_1 e_0 s + k_{-1} c$, $\dot c = k_1 e_0 s - (k_{-1} + k_2) c$ for
$t \ge 0$, and a Michaelis–Menten solution is a quadruple $(s, c, e, p)$ with
$\dot s = -k_1 e s + k_{-1} c$, $\dot c = k_1 e s - (k_{-1} + k_2) c$, $\dot e = -\dot c$,
$\dot p = k_2 c$ for $t \ge 0$, with $s(0) = s_0$, $c(0) = 0$, $e(0) = e_0$.

First, $(s^*, c^*)$ solves the linear system with $(s^*, c^*)(0) = (s_0, 0)$, and every solution of
the linear system from $(s_0, 0)$ equals $(s^*, c^*)$ for $t \ge 0$. Second, every Michaelis–Menten
solution satisfies, for all $t \ge 0$, $s_{\mathrm{low}} \le s \le s_{\mathrm{up}}$,
$s_{\mathrm{low}} \le s^* \le s_{\mathrm{up}}$, $c_{\mathrm{low}} \le c \le c_{\mathrm{up}}$ and
$c_{\mathrm{low}} \le c^* \le c_{\mathrm{up}}$. Third, for every compact set
$M \subseteq \mathbb{R}^4$ with all four coordinates of each of its points positive, its points read
as parameter vectors $(e_0, k_1, k_{-1}, k_2)$, and with $K^*$ the infimum of $k_2/k_1$ over $M$
(its minimum when $M$ is nonempty; when $M$ is empty, $K^*$ is read as $0$ and the statement holds
vacuously), there is a constant $C$ such that for all parameters in $M$, all $s_0$ with
$0 < s_0 \le K^*/2$, every Michaelis–Menten solution and all $t \ge 0$,
$\bigl|\frac{s(t) - s^*(t)}{s_0}\bigr| \le C s_0$ and
$\bigl|\frac{c(t) - c^*(t)}{s_0}\bigr| \le C s_0$. Fourth, with
$q = \sqrt{(K_M - e_0)^2 + 4 K_S e_0}$, let $r_1 = \frac{k_1}{2}(K_M + e_0 - q)$ be the slow rate,
and let $\varepsilon = \frac{4 K e_0}{(K_M + e_0)^2}$, $\hat r = \frac{k_2 e_0}{K_M + e_0}$,
$v_1 = (K_M - e_0 + q, 2 e_0)$ and $\hat v_1 = \bigl(K_M - \frac{K e_0}{K_M + e_0}, e_0\bigr)$:
$\hat r \le r_1 \le (1 + \varepsilon) \hat r$. The matrix
$\begin{pmatrix} -k_1 e_0 & k_{-1} \\ k_1 e_0 & -(k_{-1} + k_2) \end{pmatrix}$ maps $v_1$ to
$-r_1 v_1$. Every pair $(s, c)$ with $\dot s = -k_1 e_0 s + k_{-1} c$ and
$\dot c = k_1 e_0 s - (k_{-1} + k_2) c$ for $t \ge 0$ whose initial value $(s(0), c(0))$ is a
multiple of $v_1$ satisfies, for all $t \ge 0$, $|s(t) - e^{-\hat r t} s(0)| \le \varepsilon |s(0)|$
and $|c(t) - e^{-\hat r t} c(0)| \le \varepsilon |c(0)|$. For every $x \in \mathbb{R}$ the function
$y(t) = e^{-\hat r t} x$ satisfies $\dot y = -\hat r y$, the reduced equation
$\frac{d}{dt}(s, c) = -\hat r (s, c)$ in one component. Finally, in the maximum norm on
$\mathbb{R}^2$, $\|v_1 - 2 \hat v_1\| \le \varepsilon^2 \|2 \hat v_1\|$.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *The Michaelis–Menten reaction at low substrate
concentrations: Pseudo-first-order kinetics and conditions for timescale separation* (Lemma 1(b),
(c), p. 4; Lemma 2, p. 5; (7) and Proposition 2(a)–(e), p. 7; (10), p. 9; Proposition 3 with
(11)–(14), p. 10)][eilertsen2024lowsubstrate] (not read; unverified), where the parameters are
positive, Lemma 1 bounds $s$ and $c$ with no condition on $s_0$, Proposition 2(d) states all eight
inequalities of the second statement for $s_0 < K$ with $K = k_2/k_1$, and Proposition 3 states the
approximations of the fourth statement loosely, for $\varepsilon$ much smaller than $1$
(not read; unverified); the bounds on $s^*$ and $c^*$ for $s_0 \ge K$ and the explicit bounds of the
fourth statement are derived here. -/
theorem pseudoFirstOrder_approximation :
    (∀ {k₁ kb k₂ e₀ s₀ : ℝ}, 0 < k₁ → 0 < kb → 0 < k₂ → 0 < e₀ → 0 < s₀ →
      (IsLinearSolution k₁ kb k₂ e₀
          (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀)
          (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀) ∧
        linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = s₀ ∧
        linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ 0 = 0) ∧
      ∀ s c : ℝ → ℝ, IsLinearSolution k₁ kb k₂ e₀ s c → s 0 = s₀ → c 0 = 0 → ∀ t, 0 ≤ t →
        s t = linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
          c t = linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
    (∀ {k₁ kb k₂ e₀ s₀ : ℝ}, 0 < k₁ → 0 < kb → 0 < k₂ → 0 < e₀ → 0 < s₀ →
      ∀ {s c e p : ℝ → ℝ}, IsSolution k₁ kb k₂ s c e p → s 0 = s₀ → c 0 = 0 → e 0 = e₀ →
      ∀ t, 0 ≤ t →
        (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ s t ∧
          s t ≤ linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
        (linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
            linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
          linearSubstrate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
            linearSubstrate k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
        (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤ c t ∧
          c t ≤ linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t) ∧
        (linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂ + s₀) e₀ s₀ t ≤
            linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ∧
          linearComplex k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ s₀ t ≤
            linearComplex k₁ (kb / k₁ + s₀) (michaelisConstant k₁ kb k₂) e₀ s₀ t)) ∧
    (∀ M : Set (Fin 4 → ℝ), IsCompact M → (∀ π ∈ M, ∀ i, 0 < π i) →
      ∃ C : ℝ, ∀ π ∈ M, ∀ s₀ : ℝ, 0 < s₀ →
        s₀ ≤ sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' M) / 2 →
        ∀ s c e p : ℝ → ℝ, IsSolution (π 1) (π 2) (π 3) s c e p → s 0 = s₀ → c 0 = 0 →
          e 0 = π 0 → ∀ t, 0 ≤ t →
            |(s t - linearSubstrate (π 1) (π 2 / π 1) (michaelisConstant (π 1) (π 2) (π 3)) (π 0)
                s₀ t) / s₀| ≤ C * s₀ ∧
            |(c t - linearComplex (π 1) (π 2 / π 1) (michaelisConstant (π 1) (π 2) (π 3)) (π 0)
                s₀ t) / s₀| ≤ C * s₀) ∧
    (∀ {k₁ kb k₂ e₀ : ℝ}, 0 < k₁ → 0 < kb → 0 < k₂ → 0 < e₀ →
      (k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ≤
          slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ ∧
        slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ ≤
          (1 + 4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2) *
            (k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀))) ∧
      (substrateRate k₁ kb (michaelisConstant k₁ kb k₂ - e₀ +
            √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) (2 * e₀) e₀ =
          -slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ *
            (michaelisConstant k₁ kb k₂ - e₀ +
              √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) ∧
        complexRate k₁ kb k₂ (michaelisConstant k₁ kb k₂ - e₀ +
            √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) (2 * e₀) e₀ =
          -slowRate k₁ (kb / k₁) (michaelisConstant k₁ kb k₂) e₀ * (2 * e₀)) ∧
      (∀ s c : ℝ → ℝ, IsLinearSolution k₁ kb k₂ e₀ s c → ∀ a : ℝ,
        s 0 = a * (michaelisConstant k₁ kb k₂ - e₀ +
          √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀)) →
        c 0 = a * (2 * e₀) → ∀ t, 0 ≤ t →
          |s t - exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * s 0| ≤
              4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 * |s 0| ∧
            |c t - exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * c 0| ≤
              4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 * |c 0|) ∧
      (∀ x t : ℝ,
        HasDerivAt (fun t => exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * x)
          (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀)) *
            (exp (-(k₂ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) * t)) * x)) t) ∧
      ‖((michaelisConstant k₁ kb k₂ - e₀ +
            √((michaelisConstant k₁ kb k₂ - e₀) ^ 2 + 4 * (kb / k₁) * e₀), 2 * e₀) : ℝ × ℝ) -
          (2 : ℝ) • ((michaelisConstant k₁ kb k₂ -
            k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀), e₀) : ℝ × ℝ)‖ ≤
        (4 * (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2) ^ 2 *
          ‖(2 : ℝ) • ((michaelisConstant k₁ kb k₂ -
            k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀), e₀) : ℝ × ℝ)‖) :=
  ⟨fun {_ _ k₂ _ s₀} hk₁ hkb _ he₀ _ => ⟨isLinearSolution_explicit (k₂ := k₂) hk₁ hkb he₀ s₀,
      fun _ _ h hs hc _ ht => h.eq_explicit hk₁ hkb he₀ hs hc ht⟩,
    fun hk₁ hkb hk₂ he₀ hs₀ _ _ _ _ h hs hc he _ ht => sandwich hk₁ hkb hk₂ he₀ hs₀ h hs hc he ht,
    exists_uniform_error, fun hk₁ hkb hk₂ he₀ => timescale_separation hk₁ hkb hk₂ he₀⟩

end Domains.Biology.Dynamics.MichaelisMentenLowSubstrate
