/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.UrnBallHiringEmployment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The wage ladder constructed from the top hiring probability

In Delacroix and Shi's directed-search labor market, a wage ladder with $M$ rungs is built from the
top down: the hiring probability $h_M$ of the top rung fixes its queue length, its wage and its
applicants' hiring probability, and each lower rung follows from the rungs above it through the
urn-ball probabilities. The construction comes with a value of unemployment and an equilibrium
gap. The equilibrium pairs are the pairs $(M, h_M)$, with $h_M$ in a range set by the maximal
queue length, at which the construction is defined and the gap vanishes.

## Main definitions

* `Domains.Economics.Labor.WageLadder.constructedLadder`: the constructed ladder.
* `Domains.Economics.Labor.WageLadder.IsDefinedAt`: the construction is defined at $(M, h_M)$.
* `Domains.Economics.Labor.WageLadder.unemploymentValue`: its value of unemployment $J_u$.
* `Domains.Economics.Labor.WageLadder.equilibriumGap`: its equilibrium gap $\Delta(M, h_M)$.
* `Domains.Economics.Labor.WageLadder.IsEquilibriumPair`: the equilibrium pairs.

## References

* [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder*][delacroix2006directed]
  (Section 4.3, the top-rung formulas before Proposition 1, the recursion (25)–(29), the gap
  (36), and condition (24) on $h_M$; Section 2, the parameter range) (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.Labor.WageLadder

open WantedExt.Economics.UrnBallHiringEmploymentWanted

/- A rung of a wage ladder: its wage, its hiring probability, its queue length and its applicants'
hiring probability; `constructedLadder` documents each. -/
@[nolint docBlame]
structure Rung where
  wage : ℝ
  hireProb : ℝ
  queueLength : ℝ
  applicantHireProb : ℝ

attribute [nolint docBlame] Rung.wage Rung.hireProb Rung.queueLength Rung.applicantHireProb

/-- **The ladder constructed from the top hiring probability.** Fix parameters $r > 0$,
$\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, a vacancy cost $C > 0$, an application
cost $S > 0$ and output $y$, and use the urn-ball probabilities $q$ and $f$ of
`urnBallHiringEmployment C S hC hS`. For an integer $M \ge 1$ and a top hiring probability
$h_M \in (0, 1)$, the *constructed ladder* is defined from the top down:

- the top rung has $a_M = -\ln(1 - h_M)$, $q_M = h_M/a_M$, $w_M = y - (r + \sigma) C / h_M$,
  and $q_{M+1} = 0$;
- for $i = M, M - 1, \dots, 2$, once $a_M, \dots, a_i > 0$ are defined, with $q_k = q(a_k)$ and
  $f_k = f(a_k)$,

$$
w_{i-1} = w_M + \lambda_1 S - \frac{\lambda_1 q_i C}{f_i}
  - (r + \sigma) C \sum_{k=i}^{M} \frac{1}{f_k},
$$

$$
h_{i-1} = \frac{(r + \sigma + \lambda_1 q_i)\, C}{y - w_{i-1}}, \qquad
a_{i-1} = -\ln(1 - h_{i-1}), \qquad q_{i-1} = \frac{h_{i-1}}{a_{i-1}}.
$$

The value at rung $i$, $1 \le i \le M$, is the rung with wage $w_i$, hiring probability $h_i$,
queue length $a_i$ and applicants' hiring probability $q_i$, computed as $h_i / a_i$ by the
formulas for $q_M$ and $q_{i-1}$. Above the top rung the applicants' hiring probability is $0$,
so that $q_{M+1} = 0$; the other values outside $1, \dots, M$ are unrestricted. The argument `ℓ₁`
stands for $\lambda_1$. Allowing any real $r$, $\sigma$, $\lambda_1$ and $h_M$, and any $M$, is
introduced here; the ranges above are the intended ones.

Source: as defined on the repository page
`the-ladder-constructed-from-the-top-hiring-probability.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder/` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/`,
which credits [A. Delacroix and S. Shi, *Directed search on the job and the wage
ladder*][delacroix2006directed] (Section 4.3, the top-rung formulas before Proposition 1, the
recursion (25)–(29), the gap (36), and condition (24) on $h_M$; Section 2, the parameter range)
(not read; unverified). -/
noncomputable def constructedLadder (r σ ℓ₁ C S y : ℝ) (hC : 0 < C) (hS : 0 < S) (M : ℕ)
    (hM : ℝ) : ℕ → Rung :=
  let f := (urnBallHiringEmployment C S hC hS).1.offerValue
  let wM := y - (r + σ) * C / hM
  let aM := -Real.log (1 - hM)
  -- The rung `i = M - j` after `j` steps down: `(w_i, h_i, a_i, q_i, ∑_{k=i}^{M} 1 / f_k)`.
  let step : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun ⟨_, _, a, q, s⟩ =>
    let w' := wM + ℓ₁ * S - ℓ₁ * q * C / f a - (r + σ) * C * s
    let h' := (r + σ + ℓ₁ * q) * C / (y - w')
    let a' := -Real.log (1 - h')
    (w', h', a', h' / a', s + 1 / f a')
  fun i =>
    let x := step^[M - i] (wM, hM, aM, hM / aM, 1 / f aM)
    ⟨x.1, x.2.1, x.2.2.1, if i ≤ M then x.2.2.2.1 else 0⟩


/-- **Where the constructed ladder is defined.** For the parameters $r$, $\sigma$, $\lambda_1$,
$C$, $S$ and $y$ of `constructedLadder`, an integer $M \ge 1$ and a top hiring probability
$h_M \in (0, 1)$, the construction is *defined* at $(M, h_M)$ when $y - w_{i-1} > 0$ and
$h_{i-1} < 1$ at every step $i = M, M - 1, \dots, 2$, where $w_{i-1}$ and $h_{i-1}$ are the wage
and the hiring probability of rung $i - 1$. The definition also requires $M \ge 1$ and
$0 < h_M < 1$, the pairs the construction starts from.

Source: as defined on the repository page
`the-ladder-constructed-from-the-top-hiring-probability.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder/` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/`,
which credits [A. Delacroix and S. Shi, *Directed search on the job and the wage
ladder*][delacroix2006directed] (Section 4.3, the top-rung formulas before Proposition 1, the
recursion (25)–(29), the gap (36), and condition (24) on $h_M$; Section 2, the parameter range)
(not read; unverified). -/
def IsDefinedAt (r σ ℓ₁ C S y : ℝ) (hC : 0 < C) (hS : 0 < S) (M : ℕ) (hM : ℝ) : Prop :=
  1 ≤ M ∧ 0 < hM ∧ hM < 1 ∧ ∀ i, 1 ≤ i → i < M →
    0 < y - (constructedLadder r σ ℓ₁ C S y hC hS M hM i).wage ∧
      (constructedLadder r σ ℓ₁ C S y hC hS M hM i).hireProb < 1

/-- **The value of unemployment of the constructed ladder.** For the parameters $r$, $\sigma$,
$\lambda_1$, $C$, $S$ and $y$ of `constructedLadder`, an application probability
$\lambda_0 \in (0, 1)$ of an unemployed worker and unemployment income $b$, the value of
unemployment of the ladder constructed from $(M, h_M)$ is

$$
J_u = \frac{1}{r} \Bigl( b - \lambda_0 S + \lambda_0 C\, \frac{q_1}{f_1} \Bigr),
$$

where $q_1$ is the applicants' hiring probability of rung $1$ and $f_1 = f(a_1)$, with $a_1$ the
queue length of rung $1$ and $f$ the urn-ball offer function of `urnBallHiringEmployment C S hC
hS`. The argument `ℓ₀` stands for $\lambda_0$. Allowing any real $\lambda_0$ is introduced here;
the range above is the intended one.

Source: as defined on the repository page
`the-ladder-constructed-from-the-top-hiring-probability.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder/` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/`,
which credits [A. Delacroix and S. Shi, *Directed search on the job and the wage
ladder*][delacroix2006directed] (Section 4.3, the top-rung formulas before Proposition 1, the
recursion (25)–(29), the gap (36), and condition (24) on $h_M$; Section 2, the parameter range)
(not read; unverified). -/
noncomputable def unemploymentValue (r σ ℓ₁ ℓ₀ C S y b : ℝ) (hC : 0 < C) (hS : 0 < S) (M : ℕ)
    (hM : ℝ) : ℝ :=
  let R := constructedLadder r σ ℓ₁ C S y hC hS M hM 1
  1 / r * (b - ℓ₀ * S + ℓ₀ * C * R.applicantHireProb /
    (urnBallHiringEmployment C S hC hS).1.offerValue R.queueLength)

/-- **The equilibrium gap of the constructed ladder.** For the parameters $r$, $\sigma$,
$\lambda_1$, $C$, $S$ and $y$ of `constructedLadder`, an application probability
$\lambda_0 \in (0, 1)$ of an unemployed worker and unemployment income $b$, the *equilibrium gap*
of the ladder constructed from $(M, h_M)$ is

$$
\Delta(M, h_M) = \frac{w_M - b + \lambda_0 S}{r + \sigma}
  - \frac{C \lambda_0\, q_1}{(r + \sigma) f_1} - C \sum_{k=1}^{M} \frac{1}{f_k},
$$

where $w_M$ is the wage of the top rung, $q_1$ the applicants' hiring probability of rung $1$, and
$f_k = f(a_k)$, with $a_k$ the queue length of rung $k$ and $f$ the urn-ball offer function of
`urnBallHiringEmployment C S hC hS`. The argument `ℓ₀` stands for $\lambda_0$. Allowing any real
$\lambda_0$ is introduced here; the range above is the intended one.

Source: as defined on the repository page
`the-ladder-constructed-from-the-top-hiring-probability.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder/` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/`,
which credits [A. Delacroix and S. Shi, *Directed search on the job and the wage
ladder*][delacroix2006directed] (Section 4.3, the top-rung formulas before Proposition 1, the
recursion (25)–(29), the gap (36), and condition (24) on $h_M$; Section 2, the parameter range)
(not read; unverified). -/
noncomputable def equilibriumGap (r σ ℓ₁ ℓ₀ C S y b : ℝ) (hC : 0 < C) (hS : 0 < S) (M : ℕ)
    (hM : ℝ) : ℝ :=
  let L := constructedLadder r σ ℓ₁ C S y hC hS M hM
  let f := (urnBallHiringEmployment C S hC hS).1.offerValue
  ((L M).wage - b + ℓ₀ * S) / (r + σ) - C * ℓ₀ * (L 1).applicantHireProb /
      ((r + σ) * f (L 1).queueLength) - C * ∑ k ∈ Finset.Icc 1 M, 1 / f (L k).queueLength

/-- **The equilibrium pairs of the constructed ladder.** For the parameters $r$, $\sigma$,
$\lambda_1$, $C$, $S$ and $y$ of `constructedLadder`, an application probability
$\lambda_0 \in (0, 1)$ of an unemployed worker and unemployment income $b$, let $\bar a$ be the
maximal queue length of `urnBallHiringEmployment C S hC hS`. A pair $(M, h_M)$ is an
*equilibrium pair* if $1 - (1 + \bar a) e^{-\bar a} < h_M \le 1 - e^{-\bar a}$, the construction
is defined at $(M, h_M)$ (`IsDefinedAt`), and $\Delta(M, h_M) = 0$ (`equilibriumGap`). The
argument `ℓ₀` stands for $\lambda_0$. Allowing any real $\lambda_0$ is introduced here; the range
above is the intended one.

Source: as defined on the repository page
`the-ladder-constructed-from-the-top-hiring-probability.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder/` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/`,
which credits [A. Delacroix and S. Shi, *Directed search on the job and the wage
ladder*][delacroix2006directed] (Section 4.3, the top-rung formulas before Proposition 1, the
recursion (25)–(29), the gap (36), and condition (24) on $h_M$; Section 2, the parameter range)
(not read; unverified). -/
def IsEquilibriumPair (r σ ℓ₁ ℓ₀ C S y b : ℝ) (hC : 0 < C) (hS : 0 < S) (M : ℕ) (hM : ℝ) :
    Prop :=
  let ā := (urnBallHiringEmployment C S hC hS).1.maxQueueLength
  1 - (1 + ā) * Real.exp (-ā) < hM ∧ hM ≤ 1 - Real.exp (-ā) ∧
    IsDefinedAt r σ ℓ₁ C S y hC hS M hM ∧ equilibriumGap r σ ℓ₁ ℓ₀ C S y b hC hS M hM = 0

end Domains.Economics.Labor.WageLadder
