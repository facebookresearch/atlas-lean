/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights

For an admissible finite set $\mathcal H$ of $k \ge 2$ integers, a truncation level $R \ge 2$
and a smoothing parameter $\ell \ge 0$, Goldston, Pintz and Yıldırım weight an integer $n$ by
the square of
$\Lambda_R(n; \mathcal H, \ell) = \sum_{d \mid P_{\mathcal H}(n),\, d \le R} \lambda_d$, where
$P_{\mathcal H}(n) = \prod_{h \in \mathcal H} (n + h)$ and
$\lambda_d = \mu(d) (\log (R/d))^{k + \ell} / (k + \ell)!$ for $1 \le d \le R$.
`gpySieveWeights` constructs the coefficients $\lambda_d$, the detection weights
$\Lambda_R(n; \mathcal H, \ell)$ and their squares. `gpySieveCoefficient` and `gpySieveDetector`
define the coefficients and the detection weights for every finite set of integers and all
parameters.

## Implementation notes

* The coefficients are defined by cases, with $\lambda_0 = 0$ and $\lambda_d = 0$ for $d > R$,
  and the detection weight sums them over $1 \le d \le \lfloor R \rfloor$; the defining
  equations then hold by unfolding.
* `gpySieveWeights` is built from `gpySieveCoefficient` and `gpySieveDetector`, which are defined
  for all data. It keeps the admissibility of $\mathcal H$, the relation $k = |\mathcal H|$ and the
  bounds $k \ge 2$ and $R \ge 2$ as part of its statement without using them.

## References

* [D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I* (arXiv version 1,
  Section 2, (2.1), (2.8) and (2.13), and Section 3, (3.1)–(3.3))][goldston2005primes].
-/

open scoped BigOperators

@[expose] public section

namespace MetaMathlibExt

@[nolint docBlame]
def gpyTupleProduct (H : Finset ℤ) (n : ℤ) : ℤ :=
  ∏ h ∈ H, (n + h)

/-- **Goldston–Pintz–Yıldırım sieve coefficients.** For natural numbers $k$ and $\ell$, a real
number $R$ and a natural number $d$, the coefficient $\lambda_d$ is
$\mu(d) (\log (R/d))^{k + \ell} / (k + \ell)!$ when $1 \le d \le R$, where $\mu$ is the Möbius
function, and $0$ otherwise; in particular $\lambda_0 = 0$. It is defined for every $k$, $\ell$
and $R$.

Source: introduced here, for the summands of the weights of [D. A. Goldston, J. Pintz and
C. Y. Yıldırım, *Primes in tuples I* (arXiv version 1, Section 2, (2.13))][goldston2005primes],
stated there inside a sum over divisors, with $k$ the size of a tuple of integers. -/
noncomputable def gpySieveCoefficient (k : ℕ) (R : ℝ) (l : ℕ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else if (d : ℝ) ≤ R then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) / ((k + l).factorial : ℝ) *
      (Real.log (R / (d : ℝ))) ^ (k + l) else 0

/-- **Goldston–Pintz–Yıldırım detection weights.** For a finite set $\mathcal H$ of integers,
natural numbers $k$ and $\ell$, a real number $R$ and an integer $n$, the detection weight
$\Lambda_R(n; \mathcal H, \ell)$ is the sum of $\mu(d) (\log (R/d))^{k + \ell} / (k + \ell)!$
over the natural numbers $1 \le d \le \lfloor R \rfloor$ that divide
$P_{\mathcal H}(n) = \prod_{h \in \mathcal H} (n + h)$, where $\mu$ is the Möbius function. It is
defined for every $\mathcal H$, $k$, $\ell$ and $R$.

Source: introduced here, for the weights $\Lambda_R(n; \mathcal H, \ell)$ of
[D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Primes in tuples I* (arXiv version 1, Section 2,
(2.1), (2.8) and (2.13))][goldston2005primes], stated there for a set of $k$ distinct integers
between $1$ and $h$. -/
noncomputable def gpySieveDetector (H : Finset ℤ) (k : ℕ) (R : ℝ) (l : ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ (Finset.Icc (1 : ℕ) ⌊R⌋₊).filter (fun (d : ℕ) => (d : ℤ) ∣ gpyTupleProduct H n),
    gpySieveCoefficient k R l d

-- The four hypotheses describe the setting and are not used: the coefficients and the detection
-- weights are `gpySieveCoefficient` and `gpySieveDetector`, which are defined for all data.
set_option linter.unusedVariables false in
/-- **Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights.** Let
$\mathcal{H} \subset \mathbb{Z}$ be an admissible finite set of $k \ge 2$ distinct integers,
let $R \ge 2$ be a real truncation level, and let $\ell \in \mathbb{Z}_{\ge 0}$ (a natural
number) be an integer smoothing parameter. For $n \in \mathbb{Z}$ write
$P_{\mathcal{H}}(n) := \prod_{i=1}^k (n + h_i)$ (`gpyTupleProduct`). The GPY one-dimensional
Selberg sieve divisor weights are, for $d \in \mathbb{Z}_{\ge 1}$ (a positive natural number),

$$\lambda_d := \begin{cases} \dfrac{\mu(d)}{(k + \ell)!}
\left(\log \dfrac{R}{d}\right)^{k + \ell} & \text{if } d \le R, \\ 0 & \text{if } d > R,
\end{cases}$$

where $\mu$ is the Möbius function, and the corresponding nonnegative GPY detection weights
are

$$\Lambda_R(n; \mathcal{H}, \ell) := \sum_{d \mid P_{\mathcal{H}}(n)} \lambda_d,
\qquad w_n := \bigl(\Lambda_R(n; \mathcal{H}, \ell)\bigr)^2 \ge 0.$$

The bundled data is the triple $d \mapsto \lambda_d$, $n \mapsto \Lambda_R(n)$,
$n \mapsto w_n$; nonnegativity of $w_n$ follows from the square. The coefficient equation is
stated only for $0 < d$; the bundled coefficient function is indexed by $\mathbb{N}$ with the
extension $\lambda_0 := 0$, without evaluating the logarithmic formula at $0$. The detector
sum ranges over $1 \le d \le \lfloor R \rfloor_+$ with $d \mid P_{\mathcal{H}}(n)$, which
equals the displayed sum since $\lambda_d = 0$ for $d > R$. The source's distribution-level
threshold results (Goldston–Pintz–Yıldırım, Ann. of Math. 170 (2009), Section 1: Theorem 1,
if the primes have level of distribution $\theta > 1/2$, every admissible $k$-tuple with
$k \ge C(\theta)$, for an explicit constant $C(\theta)$, contains at least two primes
infinitely often; Theorem 2, unconditionally
$\liminf_{n \to \infty} (p_{n+1} - p_n) / \log p_n = 0$) are contextual applications of
these weights, not defining conditions, and are not part of this definition.

Source: D. A. Goldston, J. Pintz, and C. Y. Yıldırım, *Primes in tuples I*,
Ann. of Math. (2) 170 (2009), no. 2, 819–862, Section 2, (2.1), (2.8) and (2.13); Section 3,
(3.1)–(3.3), <https://doi.org/10.4007/annals.2009.170.819>. -/
@[nolint unusedArguments]
public noncomputable def gpySieveWeights (H : Finset ℤ) (k : ℕ) (hk : H.card = k)
    (hadm : IsAdmissibleFinset H) (hk2 : 2 ≤ k)
    (R : ℝ) (hR : 2 ≤ R) (l : ℕ) :
    { data : (ℕ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) //
      (data.1 0 = 0) ∧
      (∀ d : ℕ, 0 < d → data.1 d = if (d : ℝ) ≤ R then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) / ((k + l).factorial : ℝ) *
          (Real.log (R / (d : ℝ))) ^ (k + l) else 0) ∧
      (∀ n : ℤ, data.2.1 n =
        ∑ d ∈ (Finset.Icc (1 : ℕ) ⌊R⌋₊).filter
          (fun (d : ℕ) => (d : ℤ) ∣ gpyTupleProduct H n), data.1 d) ∧
      (∀ n : ℤ, data.2.2 n = (data.2.1 n) ^ 2) } :=
  ⟨(gpySieveCoefficient k R l, gpySieveDetector H k R l, fun n => gpySieveDetector H k R l n ^ 2),
    rfl, fun _ hd => ite_eq_right hd.ne', fun _ => rfl, fun _ => rfl⟩

end MetaMathlibExt

end
