/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The Ball–Carr–Penrose theorem for the Becker–Döring cluster equations -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology

/-- **Global solutions of the Becker–Döring equations.** For aggregation and fragmentation rates
$a, b : \mathbb{N} \to \mathbb{R}$, a family $c(t) = (c_r(t))_{r \in \mathbb{N}}$,
$t \in \mathbb{R}$, is a solution on $[0, \infty)$ of

$$\dot c_1 = -J_1 - \sum_{r \ge 1} J_r,\qquad \dot c_r = J_{r-1} - J_r\ (r \ge 2),\qquad
J_r = a_r c_1 c_r - b_{r+1} c_{r+1},$$

when: for $t \ge 0$, $c_0(t) = 0$ (the index $0$ is unused), every $c_r(t) \ge 0$, and the norm
$\|c(t)\| = \sum_r r\, |c_r(t)|$ is a convergent series; $\|c(t)\|$ is bounded on
$[0, \infty)$; each $t \mapsto c_r(t)$ is continuous on $[0, \infty)$; the functions
$t \mapsto \sum_r a_r c_r(t)$ and $t \mapsto \sum_{r \ge 2} b_r c_r(t)$ are integrable on every
$[0, T]$; and the equations hold in integrated form for all $t \ge 0$. An infinite sum of a series
that does not converge (unconditionally) is taken to be $0$.

Source: E. Hingant and R. Yvinec, *Deterministic and stochastic Becker–Döring equations: past and
recent mathematical developments*, a chapter in a Springer volume, 2017,
https://doi.org/10.1007/978-3-319-62627-7_9, read in the version arXiv:1609.00697v1, Sec. 2.1,
Definition 1, crediting J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations:
basic properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104
(1986), no. 4, 657–692, https://doi.org/10.1007/bf01211070 (not read; unverified). Integrability on
every interval $[0, T]$ and the integrated form are a choice of this definition for the source's
solutions on $[0, \infty)$. -/
def IsBeckerDoringSolution (a b : ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop :=
  let J : (ℕ → ℝ) → ℕ → ℝ := fun c r => a r * c 1 * c r - b (r + 1) * c (r + 1)
  (∀ t, 0 ≤ t → c t 0 = 0 ∧ (∀ r, 0 ≤ c t r) ∧ Summable (fun r : ℕ => (r : ℝ) * |c t r|)) ∧
  (∃ M : ℝ, ∀ t, 0 ≤ t → ∑' r : ℕ, (r : ℝ) * |c t r| ≤ M) ∧
  (∀ r, ContinuousOn (fun t => c t r) (Ici 0)) ∧
  (∀ T, 0 ≤ T → IntegrableOn (fun t => ∑' r, a r * c t r) (Icc 0 T)) ∧
  (∀ T, 0 ≤ T → IntegrableOn (fun t => ∑' r, b (r + 2) * c t (r + 2)) (Icc 0 T)) ∧
  (∀ t, 0 ≤ t → c t 1 = c 0 1 - ∫ s in (0 : ℝ)..t, (J (c s) 1 + ∑' r, J (c s) (r + 1))) ∧
  ∀ r, 2 ≤ r → ∀ t, 0 ≤ t → c t r = c 0 r + ∫ s in (0 : ℝ)..t, (J (c s) (r - 1) - J (c s) r)

/-- **Becker–Döring equations: existence, uniqueness and density conservation.** Let the rates
satisfy $a_r > 0$ for $r \ge 1$, $b_r > 0$ for $r \ge 2$, and $a_r \le K r$ for all $r \ge 1$ and
some $K > 0$. Let $c(0) = (c_r(0))$ satisfy $c_0(0) = 0$, $c_r(0) \ge 0$ and
$\sum_r r^2 c_r(0) < \infty$. Then there is exactly one solution $c$ of the Becker–Döring equations
on $[0, \infty)$ with initial value $c(0)$, and its density is conserved:
$\sum_r r\, c_r(t) = \sum_r r\, c_r(0)$ for all $t \ge 0$.

Source: E. Hingant and R. Yvinec, *Deterministic and stochastic Becker–Döring equations: past and
recent mathematical developments*, a chapter in a Springer volume, 2017,
https://doi.org/10.1007/978-3-319-62627-7_9, read in the version arXiv:1609.00697v1, Sec. 2.1,
Theorem 1 (a), crediting J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations:
basic properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104
(1986), no. 4, 657–692, https://doi.org/10.1007/bf01211070, Corollary 2.6 and Theorem 3.6
(not read; unverified). -/
public theorem_wanted ballCarrPenrose_existence_uniqueness (a b : ℕ → ℝ)
    (ha : ∀ r, 1 ≤ r → 0 < a r) (hb : ∀ r, 2 ≤ r → 0 < b r) (K : ℝ) (hK : 0 < K)
    (hKa : ∀ r, 1 ≤ r → a r ≤ K * r)
    (c₀ : ℕ → ℝ) (hc₀0 : c₀ 0 = 0) (hc₀ : ∀ r, 0 ≤ c₀ r)
    (hc₀2 : Summable (fun r : ℕ => (r : ℝ) ^ 2 * c₀ r)) :
    ∃ c : ℝ → ℕ → ℝ, IsBeckerDoringSolution a b c ∧ c 0 = c₀ ∧
      (∀ t, 0 ≤ t → ∑' r : ℕ, (r : ℝ) * c t r = ∑' r : ℕ, (r : ℝ) * c₀ r) ∧
      ∀ c' : ℝ → ℕ → ℝ, IsBeckerDoringSolution a b c' → c' 0 = c₀ →
        ∀ t, 0 ≤ t → c' t = c t

/-- **Becker–Döring equations: convergence to equilibrium and condensation.** Let the rates
satisfy $a_r > 0$ for $r \ge 1$, $b_r > 0$ for $r \ge 2$, and $a_r \le K r$, $b_r \le K r$ for all
$r \ge 1$ and some $K > 0$. Let $Q_r = \prod_{j=1}^{r-1} a_j / b_{j+1}$ (so $Q_1 = 1$), and assume
$Q_r^{1/r} \to 1/z_s$ as $r \to \infty$ for some $z_s > 0$, and that there is
$z \in [0, z_s]$ with $a_r z \le b_r$ for all sufficiently large $r$. Put
$\rho_s = \sum_r r Q_r z_s^r \in (0, \infty]$. Let $c(0)$ satisfy $c_0(0) = 0$, $c_r(0) \ge 0$,
$\sum_r r^2 c_r(0) < \infty$ and finite free energy, encoded as absolute convergence of
$\sum_r c_r(0) (\ln(c_r(0) / Q_r) - 1)$ (the logarithm of $0$ is taken to be $0$, so a term
with $c_r(0) = 0$ is $0$). Let $c$ be a solution of the Becker–Döring equations on $[0, \infty)$
with initial value $c(0)$ and density $\rho = \sum_r r\, c_r(0)$. Then:

1. if $\rho \le \rho_s$, there is $z \in [0, z_s]$ with $\sum_r r Q_r z^r = \rho$, and
   $\sum_r r\, |c_r(t) - Q_r z^r| \to 0$ as $t \to \infty$;
2. if $\rho > \rho_s$, then $c_r(t) \to Q_r z_s^r$ as $t \to \infty$ for every $r \ge 1$.

The powers $Q_r^{1/r}$ are real powers and $r$-th powers $z^r$ are natural powers.

Source: E. Hingant and R. Yvinec, *Deterministic and stochastic Becker–Döring equations: past and
recent mathematical developments*, a chapter in a Springer volume, 2017,
https://doi.org/10.1007/978-3-319-62627-7_9, read in the version arXiv:1609.00697v1, Sec. 2.2.1,
Theorem 3, crediting M. Slemrod, *Trend to equilibrium in the Becker–Döring cluster equations*,
Nonlinearity 2 (1989), no. 3, 429–443, https://doi.org/10.1088/0951-7715/2/3/004, Theorem 5.11
(not read; unverified), described in the same section there as refining J. M. Ball, J. Carr and
O. Penrose, *The Becker–Döring cluster equations: basic properties and asymptotic behaviour of
solutions*, Communications in Mathematical Physics 104 (1986), no. 4, 657–692,
https://doi.org/10.1007/bf01211070 (not read; unverified). The cited sources do not state the
second-moment hypothesis or the encoding of finite free energy by absolute convergence; they are
part of the statement to prove. -/
public theorem_wanted beckerDoring_condensation_dichotomy (a b : ℕ → ℝ)
    (ha : ∀ r, 1 ≤ r → 0 < a r) (hb : ∀ r, 2 ≤ r → 0 < b r) (K : ℝ) (hK : 0 < K)
    (hKa : ∀ r, 1 ≤ r → a r ≤ K * r) (hKb : ∀ r, 1 ≤ r → b r ≤ K * r) (zs : ℝ) (hzs : 0 < zs) :
    let Q : ℕ → ℝ := fun r => ∏ j ∈ Finset.Ico 1 r, a j / b (j + 1)
    Tendsto (fun r : ℕ => Q r ^ ((1 : ℝ) / r)) atTop (𝓝 zs⁻¹) →
    (∃ z ∈ Icc 0 zs, ∀ᶠ r in atTop, a r * z ≤ b r) →
    ∀ c : ℝ → ℕ → ℝ, IsBeckerDoringSolution a b c →
      Summable (fun r : ℕ => (r : ℝ) ^ 2 * c 0 r) →
      Summable (fun r : ℕ => c 0 r * (Real.log (c 0 r / Q r) - 1)) →
      let ρ := ∑' r : ℕ, (r : ℝ) * c 0 r
      let ρs : ENNReal := ∑' r : ℕ, ENNReal.ofReal ((r : ℝ) * Q r * zs ^ r)
      (ENNReal.ofReal ρ ≤ ρs →
        ∃ z ∈ Icc 0 zs, HasSum (fun r : ℕ => (r : ℝ) * Q r * z ^ r) ρ ∧
          Tendsto (fun t => ∑' r : ℕ, (r : ℝ) * |c t r - Q r * z ^ r|) atTop (𝓝 0)) ∧
      (ρs < ENNReal.ofReal ρ →
        ∀ r, 1 ≤ r → Tendsto (fun t => c t r) atTop (𝓝 (Q r * zs ^ r)))

end WantedExt.Chemistry.ThermodynamicsCoagulation
