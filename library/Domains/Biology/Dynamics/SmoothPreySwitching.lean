/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coexistence and its stability in a smooth prey-switching model

A predator of density $z$ feeds on a preferred prey of density $p_1$ and an alternative prey of
density $p_2$ through Lotka–Volterra terms. A hyperbolic tangent of steepness $k$ across the line
$p_1 = a_q p_2$ splits its attacks between the two prey:

$$
\dot p_1 = r_1 p_1 - p_1 z \tfrac{1 + \sigma}{2}, \quad
\dot p_2 = r_2 p_2 - p_2 z \tfrac{1 - \sigma}{2}, \quad
\dot z = e q_1 p_1 z \tfrac{1 + \sigma}{2} + e q_2 p_2 z \tfrac{1 - \sigma}{2} - m z,
$$

with $\sigma = \tanh(k (p_1 - a_q p_2))$ (`field`). This is smooth model I of Piltz, Harhanen,
Porter and Maini, with their predation coefficients $\beta_1$ and $\beta_2$ of the preferred and the
alternative prey both set to $1$, as they choose.

## Main results

* `coexistence_stability`: let $r_1 > r_2 > 0$ and let $m, e, q_1, q_2, a_q, k$ be positive.
  The coexistence state (`coexistenceState`) is a steady state; every steady state with predator
  density $r_1 + r_2$ equals it, and every steady state with both prey densities nonzero equals
  it. Its three densities are positive exactly when $k > k_0$ (`positivityThreshold`). If
  $a_q \ge q_2 / q_1$, it is linearly stable (every complex eigenvalue of the Jacobian matrix of
  the field there has negative real part) exactly when $k > k_0$. If $a_q < q_2 / q_1$, then
  $k_0 < k_1$ (`stabilityUpperBound`) and it is linearly stable exactly when $k_0 < k < k_1$.

## Implementation notes

The Jacobian matrix of the field is `MetaMathlibExt.jacobianMatrix`, and linear stability is
`Matrix.IsHurwitz` of that matrix. The limit $k \to \infty$ is not treated here.

## References

* [S. H. Piltz, L. Harhanen, M. A. Porter and P. K. Maini, *Inferring parameters of prey switching
  in a plankton 1 predator–2 prey system with a linear preference tradeoff* (§2.1 and
  Appendix A)][piltz2017inferring]
-/

@[expose] public section

open Real

namespace Domains.Biology.Dynamics.SmoothPreySwitching

/-- **Smooth prey-switching vector field.** For real numbers $r_1, r_2, m, e, q_1, q_2, a_q, k$,
the map $F : \mathbb{R}^3 \to \mathbb{R}^3$ that sends a point $(p_1, p_2, z)$ to
$(F_1, F_2, F_3)$ with

$$
F_1 = r_1 p_1 - p_1 z \frac{1 + \sigma}{2}, \quad F_2 = r_2 p_2 - p_2 z \frac{1 - \sigma}{2},
\quad F_3 = e q_1 p_1 z \frac{1 + \sigma}{2} + e q_2 p_2 z \frac{1 - \sigma}{2} - m z,
$$

where $\sigma = \tanh(k (p_1 - a_q p_2))$. It is the right-hand side of the system
$\dot p_1 = F_1$, $\dot p_2 = F_2$, $\dot z = F_3$ of the smooth prey-switching model, whose
coordinates stand for the densities of a preferred prey, an alternative prey and a predator,
with $a_q$ the slope of the switching line $p_1 = a_q p_2$ and $k$ the steepness of the switch.

Source: introduced here, for the equations (2.2) of [S. H. Piltz, L. Harhanen, M. A. Porter
and P. K. Maini, *Inferring parameters of prey switching in a plankton 1 predator–2 prey system
with a linear preference tradeoff* (§2.1, (2.2), p. 4)][piltz2017inferring] with the source's
predation coefficients $\beta_1$, $\beta_2$ of (2.1)–(2.2), for the preferred and the alternative
prey, set to $\beta_1 = \beta_2 = 1$ (§2, pp. 3–4), which is stated there for $r_1 > r_2 > 0$,
$m > 0$, $e > 0$ and $0 < q_2 < q_1 < 1$ (§2, pp. 3–4). -/
noncomputable def field (r₁ r₂ m e q₁ q₂ aq k : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r₁ * x 0 - x 0 * x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2),
    r₂ * x 1 - x 1 * x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2),
    e * q₁ * x 0 * x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2) +
      e * q₂ * x 1 * x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2) - m * x 2]

/-- **Coexistence state of the smooth prey-switching model.** For real numbers
$r_1, r_2, m, e, q_1, q_2, a_q, k$, the point $(\tilde p_1, \tilde p_2, \tilde z)$ of
$\mathbb{R}^3$ with $\tilde z = r_1 + r_2$ and

$$
\tilde p_1 = \frac{a_q m (r_1 + r_2) + e q_2 r_2 A / k}{e (q_1 a_q r_1 + q_2 r_2)}, \qquad
\tilde p_2 = \frac{m (r_1 + r_2) - e q_1 r_1 A / k}{e (q_1 a_q r_1 + q_2 r_2)},
$$

where $A = \operatorname{artanh} \frac{r_1 - r_2}{r_1 + r_2}$, with $\operatorname{artanh}$ the
inverse hyperbolic tangent on $(-1, 1)$, extended by $0$ outside $(-1, 1)$, and a quotient with
zero denominator read as $0$.

Source: introduced here, for the steady state (2.7) of [S. H. Piltz, L. Harhanen,
M. A. Porter and P. K. Maini, *Inferring parameters of prey switching in a plankton 1
predator–2 prey system with a linear preference tradeoff* (§2.1.1, (2.7),
p. 5)][piltz2017inferring], which is stated there for the model (2.2) with the source's
predation coefficients $\beta_1$, $\beta_2$ of (2.1)–(2.2), for the preferred and the alternative
prey, set to $\beta_1 = \beta_2 = 1$, and for $r_1 > r_2 > 0$, $m > 0$, $e > 0$ and
$0 < q_2 < q_1 < 1$ (§2, pp. 3–4). -/
noncomputable def coexistenceState (r₁ r₂ m e q₁ q₂ aq k : ℝ) : Fin 3 → ℝ :=
  ![(aq * m * (r₁ + r₂) + e * q₂ * r₂ * artanh ((r₁ - r₂) / (r₁ + r₂)) / k) /
      (e * (q₁ * aq * r₁ + q₂ * r₂)),
    (m * (r₁ + r₂) - e * q₁ * r₁ * artanh ((r₁ - r₂) / (r₁ + r₂)) / k) /
      (e * (q₁ * aq * r₁ + q₂ * r₂)),
    r₁ + r₂]

/-- **Threshold steepness $k_0$ of the smooth prey-switching model.** For real numbers
$r_1, r_2, m, e, q_1$, the number

$$
k_0 = \frac{e q_1 r_1 \operatorname{artanh} \frac{r_1 - r_2}{r_1 + r_2}}{m (r_1 + r_2)},
$$

with $\operatorname{artanh}$ the inverse hyperbolic tangent on $(-1, 1)$, extended by $0$
outside $(-1, 1)$, and a quotient with zero denominator read as $0$.

Source: introduced here, for the threshold $k_0$ of (2.8) of [S. H. Piltz, L. Harhanen,
M. A. Porter and P. K. Maini, *Inferring parameters of prey switching in a plankton 1
predator–2 prey system with a linear preference tradeoff* (§2.1.1, (2.8),
p. 5)][piltz2017inferring], which is stated there for $r_1 > r_2 > 0$, $m > 0$, $e > 0$ and
$0 < q_2 < q_1 < 1$ (§2, pp. 3–4). -/
noncomputable def positivityThreshold (r₁ r₂ m e q₁ : ℝ) : ℝ :=
  e * q₁ * r₁ * artanh ((r₁ - r₂) / (r₁ + r₂)) / (m * (r₁ + r₂))

/-- **Upper steepness bound $k_1$ of the smooth prey-switching model.** For real numbers
$r_1, r_2, m, e, q_1, q_2, a_q$, let $L = \log (r_1 / r_2)$ and

$$
s_0 = \tfrac12 e^2 q_1 q_2 r_1 r_2 L \bigl(2 a_q q_1 r_1 + 2 q_2 r_2 +
(q_2 r_2 - a_q q_1 r_1) L\bigr),
$$

$$
s_1 = e m \Bigl((r_1 + r_2)(a_q^2 q_1^2 r_1^2 - q_2^2 r_2^2) -
r_1 r_2 \bigl(a_q^2 q_1^2 r_1 + q_2^2 r_2 - 3 a_q q_1 q_2 (r_1 + r_2)\bigr) L\Bigr),
$$

$$
s_2 = 4 a_q m^2 (a_q q_1 - q_2) r_1 r_2 (r_1 + r_2).
$$

This is the number

$$
k_1 = \frac{-s_1 - \sqrt{s_1^2 - 4 s_2 s_0}}{2 s_2},
$$

with a quotient with zero denominator read as $0$, $\sqrt t$ read as $0$ for $t < 0$, $\log 0$
read as $0$ and $\log t$ read as $\log |t|$ for $t < 0$.

Source: introduced here, for the bound $k_1$ of Proposition 2.2 of [S. H. Piltz, L. Harhanen,
M. A. Porter and P. K. Maini, *Inferring parameters of prey switching in a plankton 1
predator–2 prey system with a linear preference tradeoff* (Proposition 2.2, p. 5; Appendix A,
(A.6), p. 16)][piltz2017inferring], with the coefficients $s_0, s_1, s_2$ of (A.6) there, which
is stated there for $a_q < q_2 / q_1$ (Proposition 2.2, p. 5) and positive parameters
(Appendix A, p. 16), with $r_1 > r_2$ and $q_2 < q_1 < 1$ (§2, pp. 3–4); the explicit value of
$k_1$ above is derived here. -/
noncomputable def stabilityUpperBound (r₁ r₂ m e q₁ q₂ aq : ℝ) : ℝ :=
  let L := log (r₁ / r₂)
  let s₀ := e ^ 2 * q₁ * q₂ * r₁ * r₂ * L *
    (2 * aq * q₁ * r₁ + 2 * q₂ * r₂ + (q₂ * r₂ - aq * q₁ * r₁) * L) / 2
  let s₁ := e * m * ((r₁ + r₂) * (aq ^ 2 * q₁ ^ 2 * r₁ ^ 2 - q₂ ^ 2 * r₂ ^ 2) -
    r₁ * r₂ * (aq ^ 2 * q₁ ^ 2 * r₁ + q₂ ^ 2 * r₂ - 3 * aq * q₁ * q₂ * (r₁ + r₂)) * L)
  let s₂ := 4 * aq * m ^ 2 * (aq * q₁ - q₂) * r₁ * r₂ * (r₁ + r₂)
  (-s₁ - Real.sqrt (s₁ ^ 2 - 4 * s₂ * s₀)) / (2 * s₂)

/-! ### Proofs -/

section Proofs

variable {r₁ r₂ m e q₁ q₂ aq k : ℝ}

-- Outline of the proofs. At a steady state with both prey densities nonzero, the two prey
-- equations force `z = r₁ + r₂` and `tanh (k (p₁ - a_q p₂)) = (r₁ - r₂) / (r₁ + r₂)`, so
-- `k (p₁ - a_q p₂)` is the artanh of that ratio (which equals `log (r₁ / r₂) / 2`), and the
-- predator equation becomes `e q₁ r₁ p₁ + e q₂ r₂ p₂ = m (r₁ + r₂)`; the coexistence state is the
-- only solution of this linear system. At that state, let `λ³ + a λ² + b λ + c` be the Jacobian
-- matrix's characteristic polynomial; main's Routh–Hurwitz test for `3 × 3` matrices turns linear
-- stability into `a > 0`, `c > 0` and `a b > c`. Here `a b - c` factors as
-- `2 r₁ r₂ / (e D² (r₁ + r₂)²) · (r₁ p̃₁ - a_q r₂ p̃₂) · s(k)` with `D = q₁ a_q r₁ + q₂ r₂` and
-- `s(k) = s₂ k² + s₁ k + s₀`, where `r₁ p̃₁ - a_q r₂ p̃₂ > 0` and `s(k₀) > 0`. For `a_q ≥ q₂ / q₁`,
-- `s₂ ≥ 0` and `s'(k₀) > 0`, so `s > 0` on `(k₀, ∞)`; for `a_q < q₂ / q₁`, `s₂ < 0`, the two roots
-- of `s` lie on either side of `k₀`, and `k₁` is the larger one.

-- The ratio `(r₁ - r₂) / (r₁ + r₂)` lies in `(0, 1)` when `r₁ > r₂ > 0`.
private theorem ratio_mem_Ioo (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    (r₁ - r₂) / (r₁ + r₂) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

-- `artanh ((r₁ - r₂) / (r₁ + r₂))` is the only real number with that hyperbolic tangent: Mathlib's
-- `Real.tanhPartialEquiv` at a point of `(-1, 1)`.
private theorem tanh_eq_ratio_iff (hr₂ : 0 < r₂) (hr : r₂ < r₁) (y : ℝ) :
    tanh y = (r₁ - r₂) / (r₁ + r₂) ↔ y = artanh ((r₁ - r₂) / (r₁ + r₂)) := by
  obtain ⟨h0, h1⟩ := ratio_mem_Ioo hr₂ hr
  exact (tanhPartialEquiv.eq_symm_apply (Set.mem_univ y) ⟨by linarith, h1⟩).symm

-- `artanh ((r₁ - r₂) / (r₁ + r₂)) = log (r₁ / r₂) / 2`.
private theorem artanh_ratio_eq (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    artanh ((r₁ - r₂) / (r₁ + r₂)) = log (r₁ / r₂) / 2 := by
  obtain ⟨h0, h1⟩ := ratio_mem_Ioo hr₂ hr
  have hR : r₁ + r₂ ≠ 0 := by linarith
  have hq : (1 + (r₁ - r₂) / (r₁ + r₂)) / (1 - (r₁ - r₂) / (r₁ + r₂)) = r₁ / r₂ := by
    rw [div_eq_div_iff (by linarith) hr₂.ne']
    field_simp
    ring
  rw [artanh_eq_half_log ⟨by linarith, h1.le⟩, hq]
  ring

-- The components of a zero of the field.
private theorem field_eq_zero_iff (x : Fin 3 → ℝ) :
    field r₁ r₂ m e q₁ q₂ aq k x = 0 ↔
      r₁ * x 0 - x 0 * x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2) = 0 ∧
      r₂ * x 1 - x 1 * x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2) = 0 ∧
      e * q₁ * x 0 * x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2) +
        e * q₂ * x 1 * x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2) - m * x 2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [field] using congrFun h 0, by simpa [field] using congrFun h 1,
      by simpa [field] using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simpa [field]

private theorem coexistenceState_zero : coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 =
    (aq * m * (r₁ + r₂) + e * q₂ * r₂ * artanh ((r₁ - r₂) / (r₁ + r₂)) / k) /
      (e * (q₁ * aq * r₁ + q₂ * r₂)) := rfl

private theorem coexistenceState_one : coexistenceState r₁ r₂ m e q₁ q₂ aq k 1 =
    (m * (r₁ + r₂) - e * q₁ * r₁ * artanh ((r₁ - r₂) / (r₁ + r₂)) / k) /
      (e * (q₁ * aq * r₁ + q₂ * r₂)) := rfl

private theorem coexistenceState_two : coexistenceState r₁ r₂ m e q₁ q₂ aq k 2 = r₁ + r₂ := rfl

-- The coexistence state lies on the line `k (p₁ - a_q p₂) = artanh ρ`.
private theorem coexistenceState_diff (hk : k ≠ 0) (he : e ≠ 0)
    (hD : q₁ * aq * r₁ + q₂ * r₂ ≠ 0) :
    k * (coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 -
      aq * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1) = artanh ((r₁ - r₂) / (r₁ + r₂)) := by
  rw [coexistenceState_zero, coexistenceState_one]
  generalize artanh ((r₁ - r₂) / (r₁ + r₂)) = A
  generalize hDdef : q₁ * aq * r₁ + q₂ * r₂ = D at hD ⊢
  field_simp
  rw [← hDdef]
  ring

-- The coexistence state lies on the line `e q₁ r₁ p₁ + e q₂ r₂ p₂ = m (r₁ + r₂)`.
private theorem coexistenceState_lin (he : e ≠ 0) (hD : q₁ * aq * r₁ + q₂ * r₂ ≠ 0) :
    e * q₁ * r₁ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 +
      e * q₂ * r₂ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1 = m * (r₁ + r₂) := by
  rw [coexistenceState_zero, coexistenceState_one]
  generalize artanh ((r₁ - r₂) / (r₁ + r₂)) = A
  generalize hDdef : q₁ * aq * r₁ + q₂ * r₂ = D at hD ⊢
  field_simp
  rw [← hDdef]
  ring

-- The two switching weights at the coexistence state.
private theorem weights (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    (r₁ + r₂) * ((1 + (r₁ - r₂) / (r₁ + r₂)) / 2) = r₁ ∧
      (r₁ + r₂) * ((1 - (r₁ - r₂) / (r₁ + r₂)) / 2) = r₂ := by
  have hR : r₁ + r₂ ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

-- The coexistence state is a steady state.
private theorem field_coexistenceState (hr₂ : 0 < r₂) (hr : r₂ < r₁) (he : 0 < e)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    field r₁ r₂ m e q₁ q₂ aq k (coexistenceState r₁ r₂ m e q₁ q₂ aq k) = 0 := by
  have hD : q₁ * aq * r₁ + q₂ * r₂ ≠ 0 := by
    have : 0 < r₁ := by linarith
    positivity
  set P := coexistenceState r₁ r₂ m e q₁ q₂ aq k with hP
  have hT : tanh (k * (P 0 - aq * P 1)) = (r₁ - r₂) / (r₁ + r₂) := by
    rw [hP, coexistenceState_diff hk.ne' he.ne' hD]
    exact (tanh_eq_ratio_iff hr₂ hr _).2 rfl
  have hlin := coexistenceState_lin (m := m) (k := k) he.ne' hD
  obtain ⟨w₁, w₂⟩ := weights hr₂ hr
  have h2 : P 2 = r₁ + r₂ := rfl
  rw [field_eq_zero_iff, hT, h2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-P 0) * w₁
  · linear_combination (-P 1) * w₂
  · linear_combination e * q₁ * P 0 * w₁ + e * q₂ * P 1 * w₂ + hlin

-- A steady state with predator density `r₁ + r₂` is the coexistence state.
private theorem eq_coexistenceState_of_two (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) {x : Fin 3 → ℝ}
    (hx : field r₁ r₂ m e q₁ q₂ aq k x = 0) (hz : x 2 = r₁ + r₂) :
    x = coexistenceState r₁ r₂ m e q₁ q₂ aq k := by
  have hr₁ : 0 < r₁ := by linarith
  have hR : 0 < r₁ + r₂ := by linarith
  have hD : 0 < q₁ * aq * r₁ + q₂ * r₂ := by positivity
  obtain ⟨h0, h1, h2⟩ := (field_eq_zero_iff x).1 hx
  rw [hz] at h0 h1 h2
  set T := tanh (k * (x 0 - aq * x 1)) with hTdef
  set ρ := (r₁ - r₂) / (r₁ + r₂) with hρ
  have hρR : (r₁ + r₂) * ρ = r₁ - r₂ := by rw [hρ]; field_simp
  have hT : T = ρ := by
    by_contra hne
    have hne' : (r₁ + r₂) / 2 * (ρ - T) ≠ 0 :=
      mul_ne_zero (by positivity) (sub_ne_zero.2 (Ne.symm hne))
    have hx0 : x 0 = 0 := by
      have h : x 0 * ((r₁ + r₂) / 2 * (ρ - T)) = 0 := by linear_combination h0 + x 0 / 2 * hρR
      exact (mul_eq_zero.1 h).resolve_right hne'
    have hx1 : x 1 = 0 := by
      have h : x 1 * ((r₁ + r₂) / 2 * (ρ - T)) = 0 := by linear_combination -h1 + x 1 / 2 * hρR
      exact (mul_eq_zero.1 h).resolve_right hne'
    rw [hx0, hx1] at h2
    have : 0 < m * (r₁ + r₂) := by positivity
    linarith
  have hA : k * (x 0 - aq * x 1) = artanh ρ := (tanh_eq_ratio_iff hr₂ hr _).1 hT
  obtain ⟨w₁, w₂⟩ := weights hr₂ hr
  rw [hT] at h2
  have hlin : e * q₁ * r₁ * x 0 + e * q₂ * r₂ * x 1 = m * (r₁ + r₂) := by
    linear_combination h2 - e * q₁ * x 0 * w₁ - e * q₂ * x 1 * w₂
  funext i
  fin_cases i
  · change x 0 = coexistenceState r₁ r₂ m e q₁ q₂ aq k 0
    rw [coexistenceState_zero, ← hρ, ← hA, eq_div_iff (by positivity)]
    field_simp
    linear_combination aq * hlin
  · change x 1 = coexistenceState r₁ r₂ m e q₁ q₂ aq k 1
    rw [coexistenceState_one, ← hρ, ← hA, eq_div_iff (by positivity)]
    field_simp
    linear_combination hlin
  · exact hz

-- A steady state whose three coordinates are nonzero is the coexistence state.
private theorem eq_coexistenceState_of_ne_zero (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) {x : Fin 3 → ℝ}
    (hx : field r₁ r₂ m e q₁ q₂ aq k x = 0) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    x = coexistenceState r₁ r₂ m e q₁ q₂ aq k := by
  obtain ⟨h0, h1, -⟩ := (field_eq_zero_iff x).1 hx
  have e0 : x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2) = r₁ := by
    have h : x 0 * (r₁ - x 2 * ((1 + tanh (k * (x 0 - aq * x 1))) / 2)) = 0 := by
      linear_combination h0
    linarith [(mul_eq_zero.1 h).resolve_left hx0]
  have e1 : x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2) = r₂ := by
    have h : x 1 * (r₂ - x 2 * ((1 - tanh (k * (x 0 - aq * x 1))) / 2)) = 0 := by
      linear_combination h1
    linarith [(mul_eq_zero.1 h).resolve_left hx1]
  exact eq_coexistenceState_of_two hr₂ hr hm he hq₁ hq₂ haq hk hx
    (by linear_combination e0 + e1)

-- The preferred-prey density of the coexistence state is positive.
private theorem coexistenceState_zero_pos (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    0 < coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 := by
  have hr₁ : 0 < r₁ := by linarith
  have hA : 0 < artanh ((r₁ - r₂) / (r₁ + r₂)) := artanh_pos (ratio_mem_Ioo hr₂ hr)
  rw [coexistenceState_zero]
  positivity

-- The alternative-prey density of the coexistence state is positive exactly when `k > k₀`.
private theorem coexistenceState_one_pos_iff (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    0 < coexistenceState r₁ r₂ m e q₁ q₂ aq k 1 ↔ positivityThreshold r₁ r₂ m e q₁ < k := by
  have hr₁ : 0 < r₁ := by linarith
  rw [coexistenceState_one, div_pos_iff_of_pos_right (by positivity), sub_pos,
    div_lt_iff₀ hk, positivityThreshold, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

-- The coexistence densities are positive exactly when `k > k₀`.
private theorem coexistenceState_pos_iff (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    (∀ i, 0 < coexistenceState r₁ r₂ m e q₁ q₂ aq k i) ↔
      positivityThreshold r₁ r₂ m e q₁ < k := by
  have h1 := coexistenceState_one_pos_iff hr₂ hr hm he hq₁ hq₂ haq hk
  constructor
  · intro h
    exact h1.1 (h 1)
  · intro h i
    fin_cases i
    · exact coexistenceState_zero_pos hr₂ hr hm he hq₁ hq₂ haq hk
    · exact h1.2 h
    · change 0 < r₁ + r₂
      linarith

-- The matrix of partial derivatives of the field at a state `x`.
private noncomputable def jac (r₁ r₂ m e q₁ q₂ aq k : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let T := tanh (k * (x 0 - aq * x 1))
  let S := (1 - T ^ 2) * k
  !![r₁ - x 2 * ((1 + T) / 2) - x 0 * x 2 * (S / 2), x 0 * x 2 * (aq * S / 2),
      -(x 0 * ((1 + T) / 2));
    x 1 * x 2 * (S / 2), r₂ - x 2 * ((1 - T) / 2) - x 1 * x 2 * (aq * S / 2),
      -(x 1 * ((1 - T) / 2));
    e * q₁ * x 2 * ((1 + T) / 2) + (e * q₁ * x 0 - e * q₂ * x 1) * x 2 * (S / 2),
      e * q₂ * x 2 * ((1 - T) / 2) - (e * q₁ * x 0 - e * q₂ * x 1) * x 2 * (aq * S / 2),
      e * q₁ * x 0 * ((1 + T) / 2) + e * q₂ * x 1 * ((1 - T) / 2) - m]

-- The field is differentiable everywhere, with derivative given by `jac`.
private theorem hasFDerivAt_field (x : Fin 3 → ℝ) :
    HasFDerivAt (field r₁ r₂ m e q₁ q₂ aq k)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac r₁ r₂ m e q₁ q₂ aq k x))) x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hu : HasFDerivAt (fun y : Fin 3 → ℝ => k * (y 0 - aq * y 1))
      (k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 -
        aq • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x :=
    ((hp 0).sub ((hp 1).const_mul aq)).const_mul k
  have hσp := (((hasDerivAt_tanh (k * (x 0 - aq * x 1))).const_add 1).div_const
    2).comp_hasFDerivAt x hu
  have hσm := (((hasDerivAt_tanh (k * (x 0 - aq * x 1))).const_sub 1).div_const
    2).comp_hasFDerivAt x hu
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine HasFDerivAt.congr_fderiv
      (((hp 0).const_mul r₁).sub (((hp 0).mul (hp 2)).mul hσp)) ?_
    ext w
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · refine HasFDerivAt.congr_fderiv
      (((hp 1).const_mul r₂).sub (((hp 1).mul (hp 2)).mul hσm)) ?_
    ext w
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · refine HasFDerivAt.congr_fderiv
      (((((hp 0).const_mul (e * q₁)).mul (hp 2)).mul hσp).add
        ((((hp 1).const_mul (e * q₂)).mul (hp 2)).mul hσm) |>.sub ((hp 2).const_mul m)) ?_
    ext w
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring

-- The Jacobian matrix of the field is `jac`.
private theorem jacobianMatrix_field (x : Fin 3 → ℝ) :
    MetaMathlibExt.jacobianMatrix (field r₁ r₂ m e q₁ q₂ aq k) x =
      jac r₁ r₂ m e q₁ q₂ aq k x := by
  rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _
    (hasFDerivAt_field x).differentiableAt, (hasFDerivAt_field x).fderiv]
  simp

-- The Jacobian matrix at the coexistence state, written with its prey densities `p₁, p₂`.
private noncomputable def coexJac (r₁ r₂ e q₁ q₂ aq k p₁ p₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(2 * k * r₁ * r₂ * p₁ / (r₁ + r₂)), 2 * k * aq * r₁ * r₂ * p₁ / (r₁ + r₂),
      -(r₁ * p₁ / (r₁ + r₂));
    2 * k * r₁ * r₂ * p₂ / (r₁ + r₂), -(2 * k * aq * r₁ * r₂ * p₂ / (r₁ + r₂)),
      -(r₂ * p₂ / (r₁ + r₂));
    e * q₁ * r₁ + 2 * e * k * r₁ * r₂ * (q₁ * p₁ - q₂ * p₂) / (r₁ + r₂),
      e * q₂ * r₂ - 2 * e * k * aq * r₁ * r₂ * (q₁ * p₁ - q₂ * p₂) / (r₁ + r₂), 0]

-- At the coexistence state the matrix of partial derivatives is `coexJac`.
private theorem jac_coexistenceState (hr₂ : 0 < r₂) (hr : r₂ < r₁) (he : 0 < e)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    jac r₁ r₂ m e q₁ q₂ aq k (coexistenceState r₁ r₂ m e q₁ q₂ aq k) =
      coexJac r₁ r₂ e q₁ q₂ aq k (coexistenceState r₁ r₂ m e q₁ q₂ aq k 0)
        (coexistenceState r₁ r₂ m e q₁ q₂ aq k 1) := by
  have hr₁ : 0 < r₁ := by linarith
  have hR : r₁ + r₂ ≠ 0 := by linarith
  have hD : q₁ * aq * r₁ + q₂ * r₂ ≠ 0 := by positivity
  have hlin := coexistenceState_lin (m := m) (k := k) he.ne' hD
  set P := coexistenceState r₁ r₂ m e q₁ q₂ aq k with hP
  have hT : tanh (k * (P 0 - aq * P 1)) = (r₁ - r₂) / (r₁ + r₂) := by
    rw [hP, coexistenceState_diff hk.ne' he.ne' hD]
    exact (tanh_eq_ratio_iff hr₂ hr _).2 rfl
  have h2 : P 2 = r₁ + r₂ := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac, coexJac, hT, h2] <;> field_simp <;> ring_nf
  linear_combination 2 * hlin

-- The coefficients of the characteristic polynomial `λ³ + a λ² + b λ + c` of `coexJac`:
-- `a`, `c`, and the factorization of `a b - c`.
private theorem coexJac_coeffs (hR : r₁ + r₂ ≠ 0) (p₁ p₂ : ℝ) :
    (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂).charpoly.coeff 2 =
        2 * k * r₁ * r₂ * (p₁ + aq * p₂) / (r₁ + r₂) ∧
      (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂).charpoly.coeff 0 =
        2 * e * k * r₁ * r₂ * (q₁ * aq * r₁ + q₂ * r₂) * p₁ * p₂ / (r₁ + r₂) ∧
      (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂).charpoly.coeff 2 *
          (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂).charpoly.coeff 1 -
          (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂).charpoly.coeff 0 =
        2 * e * k * r₁ * r₂ / (r₁ + r₂) ^ 3 * (r₁ * p₁ - aq * r₂ * p₂) *
          ((r₁ + r₂) * (q₁ * r₁ * p₁ - q₂ * r₂ * p₂) +
            2 * r₁ * r₂ * k * (p₁ + aq * p₂) * (q₁ * p₁ - q₂ * p₂)) := by
  obtain ⟨c2, c1, c0⟩ := Matrix.charpoly_coeff_fin_three (coexJac r₁ r₂ e q₁ q₂ aq k p₁ p₂)
  rw [c2, c1, c0]
  simp only [coexJac, Matrix.trace_fin_three, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

-- The coefficients `s₀, s₁, s₂` of the quadratic `s` in the docstring of `stabilityUpperBound`.
private noncomputable def sCoeff₀ (r₁ r₂ e q₁ q₂ aq : ℝ) : ℝ :=
  e ^ 2 * q₁ * q₂ * r₁ * r₂ * log (r₁ / r₂) *
    (2 * aq * q₁ * r₁ + 2 * q₂ * r₂ + (q₂ * r₂ - aq * q₁ * r₁) * log (r₁ / r₂)) / 2

private noncomputable def sCoeff₁ (r₁ r₂ m e q₁ q₂ aq : ℝ) : ℝ :=
  e * m * ((r₁ + r₂) * (aq ^ 2 * q₁ ^ 2 * r₁ ^ 2 - q₂ ^ 2 * r₂ ^ 2) -
    r₁ * r₂ * (aq ^ 2 * q₁ ^ 2 * r₁ + q₂ ^ 2 * r₂ - 3 * aq * q₁ * q₂ * (r₁ + r₂)) *
      log (r₁ / r₂))

private noncomputable def sCoeff₂ (r₁ r₂ m q₁ q₂ aq : ℝ) : ℝ :=
  4 * aq * m ^ 2 * (aq * q₁ - q₂) * r₁ * r₂ * (r₁ + r₂)

-- The quadratic `s(k) = s₂ k² + s₁ k + s₀`.
private noncomputable def sPoly (r₁ r₂ m e q₁ q₂ aq k : ℝ) : ℝ :=
  sCoeff₂ r₁ r₂ m q₁ q₂ aq * k ^ 2 + sCoeff₁ r₁ r₂ m e q₁ q₂ aq * k + sCoeff₀ r₁ r₂ e q₁ q₂ aq

private theorem stabilityUpperBound_eq : stabilityUpperBound r₁ r₂ m e q₁ q₂ aq =
    (-sCoeff₁ r₁ r₂ m e q₁ q₂ aq - Real.sqrt (sCoeff₁ r₁ r₂ m e q₁ q₂ aq ^ 2 -
      4 * sCoeff₂ r₁ r₂ m q₁ q₂ aq * sCoeff₀ r₁ r₂ e q₁ q₂ aq)) /
      (2 * sCoeff₂ r₁ r₂ m q₁ q₂ aq) := rfl

-- At the coexistence state, the last factor of `a b - c` is `(r₁ + r₂) s(k) / (e² D² k)`.
private theorem stabilityFactor_eq (hr₂ : 0 < r₂) (hr : r₂ < r₁) (he : 0 < e) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    e ^ 2 * (q₁ * aq * r₁ + q₂ * r₂) ^ 2 * k *
        ((r₁ + r₂) * (q₁ * r₁ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 -
            q₂ * r₂ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1) +
          2 * r₁ * r₂ * k * (coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 +
            aq * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1) *
            (q₁ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 -
              q₂ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1)) =
      (r₁ + r₂) * sPoly r₁ r₂ m e q₁ q₂ aq k := by
  have hr₁ : 0 < r₁ := by linarith
  have hD : q₁ * aq * r₁ + q₂ * r₂ ≠ 0 := by positivity
  rw [coexistenceState_zero, coexistenceState_one, artanh_ratio_eq hr₂ hr]
  simp only [sPoly, sCoeff₀, sCoeff₁, sCoeff₂]
  generalize log (r₁ / r₂) = L
  generalize hDdef : q₁ * aq * r₁ + q₂ * r₂ = D at hD ⊢
  have hk' : k ≠ 0 := hk.ne'
  have he' : e ≠ 0 := he.ne'
  field_simp
  rw [← hDdef]
  ring

-- The weighted difference `r₁ p₁ - a_q r₂ p₂` of the coexistence densities is positive.
private theorem weighted_diff_pos (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m) (he : 0 < e)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    0 < r₁ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 -
      aq * r₂ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1 := by
  have hr₁ : 0 < r₁ := by linarith
  have hd : 0 < r₁ - r₂ := sub_pos.2 hr
  have hA : 0 < artanh ((r₁ - r₂) / (r₁ + r₂)) := artanh_pos (ratio_mem_Ioo hr₂ hr)
  have hD : 0 < q₁ * aq * r₁ + q₂ * r₂ := by positivity
  have h : r₁ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 0 -
      aq * r₂ * coexistenceState r₁ r₂ m e q₁ q₂ aq k 1 =
      (aq * m * (r₁ + r₂) * (r₁ - r₂) +
        e * r₁ * r₂ * (q₂ + aq * q₁) * artanh ((r₁ - r₂) / (r₁ + r₂)) / k) /
        (e * (q₁ * aq * r₁ + q₂ * r₂)) := by
    rw [coexistenceState_zero, coexistenceState_one]
    field_simp
    ring
  rw [h]
  positivity

-- Linear stability of the coexistence state: `k > k₀` and `s(k) > 0`.
private theorem isHurwitz_coexistence_iff (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    (MetaMathlibExt.jacobianMatrix (field r₁ r₂ m e q₁ q₂ aq k)
        (coexistenceState r₁ r₂ m e q₁ q₂ aq k)).IsHurwitz ↔
      positivityThreshold r₁ r₂ m e q₁ < k ∧ 0 < sPoly r₁ r₂ m e q₁ q₂ aq k := by
  have hr₁ : 0 < r₁ := by linarith
  have hR : 0 < r₁ + r₂ := by linarith
  have hD : 0 < q₁ * aq * r₁ + q₂ * r₂ := by positivity
  have hP0 := coexistenceState_zero_pos hr₂ hr hm he hq₁ hq₂ haq hk
  have hP1 := coexistenceState_one_pos_iff hr₂ hr hm he hq₁ hq₂ haq hk
  have hrp := weighted_diff_pos hr₂ hr hm he hq₁ hq₂ haq hk
  have hY := stabilityFactor_eq (m := m) hr₂ hr he hq₁ hq₂ haq hk
  rw [jacobianMatrix_field, jac_coexistenceState hr₂ hr he hq₁ hq₂ haq hk,
    Matrix.isHurwitz_iff_charpoly_coeff_fin_three]
  obtain ⟨c2, c0, cdiff⟩ := coexJac_coeffs (e := e) (q₁ := q₁) (q₂ := q₂) (aq := aq) (k := k)
    hR.ne' (coexistenceState r₁ r₂ m e q₁ q₂ aq k 0) (coexistenceState r₁ r₂ m e q₁ q₂ aq k 1)
  set P := coexistenceState r₁ r₂ m e q₁ q₂ aq k with hP
  set J := coexJac r₁ r₂ e q₁ q₂ aq k (P 0) (P 1) with hJ
  set Y := (r₁ + r₂) * (q₁ * r₁ * P 0 - q₂ * r₂ * P 1) +
    2 * r₁ * r₂ * k * (P 0 + aq * P 1) * (q₁ * P 0 - q₂ * P 1) with hYdef
  have hfac : 0 < 2 * e * k * r₁ * r₂ / (r₁ + r₂) ^ 3 * (r₁ * P 0 - aq * r₂ * P 1) := by
    positivity
  have hYs : 0 < Y ↔ 0 < sPoly r₁ r₂ m e q₁ q₂ aq k := by
    have hc : 0 < e ^ 2 * (q₁ * aq * r₁ + q₂ * r₂) ^ 2 * k := by positivity
    constructor
    · intro h
      have : 0 < (r₁ + r₂) * sPoly r₁ r₂ m e q₁ q₂ aq k := hY ▸ mul_pos hc h
      exact pos_of_mul_pos_right this hR.le
    · intro h
      have : 0 < e ^ 2 * (q₁ * aq * r₁ + q₂ * r₂) ^ 2 * k * Y := hY ▸ mul_pos hR h
      exact pos_of_mul_pos_right this hc.le
  constructor
  · rintro ⟨-, hc, hlt⟩
    have h1 : 0 < P 1 := by
      rw [c0] at hc
      have h' : 0 < 2 * e * k * r₁ * r₂ * (q₁ * aq * r₁ + q₂ * r₂) * P 0 * P 1 :=
        (div_pos_iff_of_pos_right hR).1 hc
      exact pos_of_mul_pos_right h' (by positivity)
    refine ⟨hP1.1 h1, hYs.1 ?_⟩
    have hd : 0 < 2 * e * k * r₁ * r₂ / (r₁ + r₂) ^ 3 * (r₁ * P 0 - aq * r₂ * P 1) * Y := by
      rw [← cdiff]
      linarith
    exact pos_of_mul_pos_right hd hfac.le
  · rintro ⟨hk0, hs⟩
    have h1 := hP1.2 hk0
    refine ⟨by rw [c2]; positivity, by rw [c0]; positivity, ?_⟩
    have hd : 0 < 2 * e * k * r₁ * r₂ / (r₁ + r₂) ^ 3 * (r₁ * P 0 - aq * r₂ * P 1) * Y :=
      mul_pos hfac (hYs.2 hs)
    rw [← cdiff] at hd
    linarith

-- `s(k₀)` in closed form.
private theorem sPoly_threshold (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m) :
    sPoly r₁ r₂ m e q₁ q₂ aq (positivityThreshold r₁ r₂ m e q₁) =
      e ^ 2 * q₁ * r₁ * (q₁ * aq * r₁ + q₂ * r₂) ^ 2 * log (r₁ / r₂) *
        (r₁ + r₂ + r₂ * log (r₁ / r₂)) / (2 * (r₁ + r₂)) := by
  have hR : r₁ + r₂ ≠ 0 := by linarith
  rw [positivityThreshold, artanh_ratio_eq hr₂ hr]
  simp only [sPoly, sCoeff₀, sCoeff₁, sCoeff₂]
  generalize log (r₁ / r₂) = L
  have hm' : m ≠ 0 := hm.ne'
  field_simp
  ring

-- `s'(k₀) = 2 s₂ k₀ + s₁` in closed form.
private theorem sDeriv_threshold (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m) :
    2 * sCoeff₂ r₁ r₂ m q₁ q₂ aq * positivityThreshold r₁ r₂ m e q₁ +
        sCoeff₁ r₁ r₂ m e q₁ q₂ aq =
      e * m * (q₁ * aq * r₁ + q₂ * r₂) * ((r₁ + r₂) * (aq * q₁ * r₁ - q₂ * r₂) +
        (3 * aq * q₁ - q₂) * r₁ * r₂ * log (r₁ / r₂)) := by
  have hR : r₁ + r₂ ≠ 0 := by linarith
  rw [positivityThreshold, artanh_ratio_eq hr₂ hr]
  simp only [sCoeff₁, sCoeff₂]
  generalize log (r₁ / r₂) = L
  have hm' : m ≠ 0 := hm.ne'
  field_simp
  ring

-- The expansion of `s` around `k₀`.
private theorem sPoly_expand (k₀ : ℝ) :
    sPoly r₁ r₂ m e q₁ q₂ aq k = sPoly r₁ r₂ m e q₁ q₂ aq k₀ +
      (2 * sCoeff₂ r₁ r₂ m q₁ q₂ aq * k₀ + sCoeff₁ r₁ r₂ m e q₁ q₂ aq) * (k - k₀) +
      sCoeff₂ r₁ r₂ m q₁ q₂ aq * (k - k₀) ^ 2 := by
  simp only [sPoly]
  ring

-- `s(k₀) > 0`.
private theorem sPoly_threshold_pos (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m) (he : 0 < e)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) :
    0 < sPoly r₁ r₂ m e q₁ q₂ aq (positivityThreshold r₁ r₂ m e q₁) := by
  have hr₁ : 0 < r₁ := by linarith
  have hL : 0 < log (r₁ / r₂) := log_pos ((one_lt_div hr₂).2 hr)
  rw [sPoly_threshold hr₂ hr hm]
  positivity

-- Steep tradeoff: `s(k) > 0` for every `k > k₀`.
private theorem sPoly_pos_of_steep (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m) (he : 0 < e)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (ha : q₂ ≤ aq * q₁)
    (hk0 : positivityThreshold r₁ r₂ m e q₁ < k) :
    0 < sPoly r₁ r₂ m e q₁ q₂ aq k := by
  have hr₁ : 0 < r₁ := by linarith
  have hL : 0 < log (r₁ / r₂) := log_pos ((one_lt_div hr₂).2 hr)
  have h1 : 0 < aq * q₁ * r₁ - q₂ * r₂ := by nlinarith
  have h2 : 0 < 3 * aq * q₁ - q₂ := by linarith
  have hs1 : 0 < 2 * sCoeff₂ r₁ r₂ m q₁ q₂ aq * positivityThreshold r₁ r₂ m e q₁ +
      sCoeff₁ r₁ r₂ m e q₁ q₂ aq := by
    rw [sDeriv_threshold hr₂ hr hm]
    positivity
  have hs2 : 0 ≤ sCoeff₂ r₁ r₂ m q₁ q₂ aq := by
    have : 0 ≤ aq * q₁ - q₂ := by linarith
    simp only [sCoeff₂]
    positivity
  have hs0 := sPoly_threshold_pos hr₂ hr hm he hq₁ hq₂ haq
  have hd : 0 < k - positivityThreshold r₁ r₂ m e q₁ := sub_pos.2 hk0
  rw [sPoly_expand (positivityThreshold r₁ r₂ m e q₁)]
  positivity

-- Shallow tradeoff: `k₀ < k₁`, and for `k > k₀`, `s(k) > 0` exactly when `k < k₁`.
private theorem sPoly_pos_iff_of_shallow (hr₂ : 0 < r₂) (hr : r₂ < r₁) (hm : 0 < m)
    (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (ha : aq * q₁ < q₂) :
    positivityThreshold r₁ r₂ m e q₁ < stabilityUpperBound r₁ r₂ m e q₁ q₂ aq ∧
      (positivityThreshold r₁ r₂ m e q₁ < k →
        (0 < sPoly r₁ r₂ m e q₁ q₂ aq k ↔ k < stabilityUpperBound r₁ r₂ m e q₁ q₂ aq)) := by
  have hr₁ : 0 < r₁ := by linarith
  have hs2 : sCoeff₂ r₁ r₂ m q₁ q₂ aq < 0 := by
    have : aq * q₁ - q₂ < 0 := by linarith
    simp only [sCoeff₂]
    have hpos : 0 < 4 * aq * m ^ 2 * r₁ * r₂ * (r₁ + r₂) := by positivity
    nlinarith
  have hC := sPoly_threshold_pos (aq := aq) (q₂ := q₂) hr₂ hr hm he hq₁ hq₂ haq
  rw [stabilityUpperBound_eq]
  set k₀ := positivityThreshold r₁ r₂ m e q₁ with hk₀
  set s₀ := sCoeff₀ r₁ r₂ e q₁ q₂ aq with hs₀
  set s₁ := sCoeff₁ r₁ r₂ m e q₁ q₂ aq with hs₁
  set s₂ := sCoeff₂ r₁ r₂ m q₁ q₂ aq with hs₂
  set B := 2 * s₂ * k₀ + s₁ with hB
  have hΔ : s₁ ^ 2 - 4 * s₂ * s₀ = B ^ 2 - 4 * s₂ * sPoly r₁ r₂ m e q₁ q₂ aq k₀ := by
    simp only [hB, sPoly, ← hs₀, ← hs₁, ← hs₂]
    ring
  have hΔpos : B ^ 2 < s₁ ^ 2 - 4 * s₂ * s₀ := by
    rw [hΔ]
    nlinarith
  set sq := Real.sqrt (s₁ ^ 2 - 4 * s₂ * s₀) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsq2 : sq ^ 2 = s₁ ^ 2 - 4 * s₂ * s₀ := Real.sq_sqrt (by nlinarith)
  obtain ⟨hB1, hB2⟩ := abs_lt_of_sq_lt_sq' (hsq2 ▸ hΔpos) hsq0
  have h2s : 2 * s₂ < 0 := by linarith
  have hk₁ : k₀ < (-s₁ - sq) / (2 * s₂) := by
    rw [lt_div_iff_of_neg h2s]
    linarith
  refine ⟨hk₁, fun hk0 => ?_⟩
  have hk₁' : (-s₁ + sq) / (2 * s₂) < k := by
    rw [div_lt_iff_of_neg h2s]
    nlinarith
  have hfac : sPoly r₁ r₂ m e q₁ q₂ aq k =
      s₂ * (k - (-s₁ - sq) / (2 * s₂)) * (k - (-s₁ + sq) / (2 * s₂)) := by
    have hs2' : s₂ ≠ 0 := hs2.ne
    simp only [sPoly, ← hs₀, ← hs₁, ← hs₂]
    field_simp
    linear_combination hsq2
  have hpos' : 0 < k - (-s₁ + sq) / (2 * s₂) := sub_pos.2 hk₁'
  rw [hfac]
  constructor
  · intro h
    have h' : 0 < s₂ * (k - (-s₁ - sq) / (2 * s₂)) := pos_of_mul_pos_left h hpos'.le
    have : k - (-s₁ - sq) / (2 * s₂) < 0 := neg_of_mul_pos_right h' hs2.le
    linarith
  · intro h
    have : 0 < s₂ * (k - (-s₁ - sq) / (2 * s₂)) := mul_pos_of_neg_of_neg hs2 (by linarith)
    positivity

end Proofs

/-- **Coexistence state and its linear stability in the smooth prey-switching model.** Let
$r_1 > r_2 > 0$ and let $m, e, q_1, q_2, a_q, k$ be positive real numbers. Let
$F : \mathbb{R}^3 \to \mathbb{R}^3$ send a point $(p_1, p_2, z)$ to $(F_1, F_2, F_3)$ with

$$
F_1 = r_1 p_1 - p_1 z \frac{1 + \sigma}{2}, \quad F_2 = r_2 p_2 - p_2 z \frac{1 - \sigma}{2},
\quad F_3 = e q_1 p_1 z \frac{1 + \sigma}{2} + e q_2 p_2 z \frac{1 - \sigma}{2} - m z,
$$

where $\sigma = \tanh(k (p_1 - a_q p_2))$. This is the smooth prey-switching model
$\dot p_1 = F_1$, $\dot p_2 = F_2$, $\dot z = F_3$, in which a predator of density $z$ switches
between a preferred prey of density $p_1$ and an alternative prey of density $p_2$ across the
line $p_1 = a_q p_2$, with steepness $k$. Write $\rho = \frac{r_1 - r_2}{r_1 + r_2}$,
$A = \operatorname{artanh} \rho$ (the inverse hyperbolic tangent), $D = q_1 a_q r_1 + q_2 r_2$
and $L = \log (r_1 / r_2)$, and let $\tilde P = (\tilde p_1, \tilde p_2, \tilde z)$ with
$\tilde z = r_1 + r_2$ and

$$
\tilde p_1 = \frac{a_q m (r_1 + r_2) + e q_2 r_2 A / k}{e D}, \qquad
\tilde p_2 = \frac{m (r_1 + r_2) - e q_1 r_1 A / k}{e D}.
$$

Let

$$
k_0 = \frac{e q_1 r_1 A}{m (r_1 + r_2)}, \qquad
k_1 = \frac{-s_1 - \sqrt{s_1^2 - 4 s_2 s_0}}{2 s_2},
$$

where

$$
s_0 = \tfrac12 e^2 q_1 q_2 r_1 r_2 L \bigl(2 a_q q_1 r_1 + 2 q_2 r_2 +
(q_2 r_2 - a_q q_1 r_1) L\bigr),
$$

$$
s_1 = e m \Bigl((r_1 + r_2)(a_q^2 q_1^2 r_1^2 - q_2^2 r_2^2) -
r_1 r_2 \bigl(a_q^2 q_1^2 r_1 + q_2^2 r_2 - 3 a_q q_1 q_2 (r_1 + r_2)\bigr) L\Bigr),
$$

$$
s_2 = 4 a_q m^2 (a_q q_1 - q_2) r_1 r_2 (r_1 + r_2).
$$

Call $\tilde P$ linearly stable when every complex eigenvalue of the Jacobian matrix of $F$ at
$\tilde P$ (the $3 \times 3$ matrix of the partial derivatives of $F_1, F_2, F_3$ with respect
to $p_1, p_2, z$ there) has negative real part. Then:

1. $0 < \rho < 1$, and $A$ is the only real number whose hyperbolic tangent is $\rho$;
2. $F(\tilde P) = 0$;
3. every zero of $F$ with $z = r_1 + r_2$ equals $\tilde P$, and every zero of $F$ with
   $p_1 \ne 0$ and $p_2 \ne 0$ equals $\tilde P$;
4. $\tilde p_1$, $\tilde p_2$ and $\tilde z$ are all positive if and only if $k > k_0$;
5. if $a_q \ge q_2 / q_1$, then $\tilde P$ is linearly stable exactly when $k > k_0$;
6. if $a_q < q_2 / q_1$, then $k_0 < k_1$, and $\tilde P$ is linearly stable exactly when
   $k_0 < k < k_1$.

Source: [S. H. Piltz, L. Harhanen, M. A. Porter and P. K. Maini, *Inferring parameters of prey
switching in a plankton 1 predator–2 prey system with a linear preference tradeoff* (§2.1.1,
(2.6)–(2.8) and Propositions 2.1–2.2, pp. 4–5; Appendix A, pp. 15–17)][piltz2017inferring],
which gives the state (2.7) as a steady state and as the only possible steady state with positive
densities, the positivity of its three densities for $k > k_0$ (2.8), and Propositions 2.1–2.2,
with stability in the linear (Routh–Hurwitz) sense (Appendix A, p. 16), for the model (2.2) with
the source's predation coefficients $\beta_1$, $\beta_2$ of (2.1)–(2.2), for the preferred and the
alternative prey, set to $\beta_1 = \beta_2 = 1$, and for $r_1 > r_2 > 0$, $m > 0$, $e > 0$ and
$0 < q_2 < q_1 < 1$ (§2, pp. 3–4); item 1, the two uniqueness statements of item 3, the
implication from positivity of the three densities to $k > k_0$ in item 4, the statement for all
positive $q_1$ and $q_2$, and the explicit value of $k_1$ are derived here. -/
theorem coexistence_stability {r₁ r₂ m e q₁ q₂ aq k : ℝ} (hr₂ : 0 < r₂) (hr : r₂ < r₁)
    (hm : 0 < m) (he : 0 < e) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (haq : 0 < aq) (hk : 0 < k) :
    (r₁ - r₂) / (r₁ + r₂) ∈ Set.Ioo 0 1 ∧
      (∀ y : ℝ, tanh y = (r₁ - r₂) / (r₁ + r₂) ↔ y = artanh ((r₁ - r₂) / (r₁ + r₂))) ∧
      field r₁ r₂ m e q₁ q₂ aq k (coexistenceState r₁ r₂ m e q₁ q₂ aq k) = 0 ∧
      (∀ x : Fin 3 → ℝ, field r₁ r₂ m e q₁ q₂ aq k x = 0 → x 2 = r₁ + r₂ →
        x = coexistenceState r₁ r₂ m e q₁ q₂ aq k) ∧
      (∀ x : Fin 3 → ℝ, field r₁ r₂ m e q₁ q₂ aq k x = 0 → x 0 ≠ 0 → x 1 ≠ 0 →
        x = coexistenceState r₁ r₂ m e q₁ q₂ aq k) ∧
      ((∀ i, 0 < coexistenceState r₁ r₂ m e q₁ q₂ aq k i) ↔
        positivityThreshold r₁ r₂ m e q₁ < k) ∧
      (q₂ / q₁ ≤ aq →
        ((MetaMathlibExt.jacobianMatrix (field r₁ r₂ m e q₁ q₂ aq k)
            (coexistenceState r₁ r₂ m e q₁ q₂ aq k)).IsHurwitz ↔
          positivityThreshold r₁ r₂ m e q₁ < k)) ∧
      (aq < q₂ / q₁ →
        positivityThreshold r₁ r₂ m e q₁ < stabilityUpperBound r₁ r₂ m e q₁ q₂ aq ∧
          ((MetaMathlibExt.jacobianMatrix (field r₁ r₂ m e q₁ q₂ aq k)
              (coexistenceState r₁ r₂ m e q₁ q₂ aq k)).IsHurwitz ↔
            positivityThreshold r₁ r₂ m e q₁ < k ∧
              k < stabilityUpperBound r₁ r₂ m e q₁ q₂ aq)) := by
  refine ⟨ratio_mem_Ioo hr₂ hr, tanh_eq_ratio_iff hr₂ hr,
    field_coexistenceState hr₂ hr he hq₁ hq₂ haq hk,
    fun x hx hz => eq_coexistenceState_of_two hr₂ hr hm he hq₁ hq₂ haq hk hx hz,
    fun x hx h0 h1 => eq_coexistenceState_of_ne_zero hr₂ hr hm he hq₁ hq₂ haq hk hx h0 h1,
    coexistenceState_pos_iff hr₂ hr hm he hq₁ hq₂ haq hk, fun ha => ?_, fun ha => ?_⟩
  · rw [isHurwitz_coexistence_iff hr₂ hr hm he hq₁ hq₂ haq hk]
    have ha' : q₂ ≤ aq * q₁ := (div_le_iff₀ hq₁).1 ha
    exact ⟨fun h => h.1, fun h => ⟨h, sPoly_pos_of_steep hr₂ hr hm he hq₁ hq₂ haq ha' h⟩⟩
  · have ha' : aq * q₁ < q₂ := (lt_div_iff₀ hq₁).1 ha
    obtain ⟨hk₁, hiff⟩ := sPoly_pos_iff_of_shallow (k := k) hr₂ hr hm he hq₁ hq₂ haq ha'
    refine ⟨hk₁, ?_⟩
    rw [isHurwitz_coexistence_iff hr₂ hr hm he hq₁ hq₂ haq hk]
    exact ⟨fun h => ⟨h.1, (hiff h.1).1 h.2⟩, fun h => ⟨h.1, (hiff h.1).2 h.2⟩⟩

end Domains.Biology.Dynamics.SmoothPreySwitching
