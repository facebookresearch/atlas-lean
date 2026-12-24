/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.GeneralizedMeanMerging

/-!
# Power-mean merging functions: asymptotic precision and precision

Target statements from Section 3.2 of Vovk and Wang about $c_r M_{r,K}$, where $M_{r,K}$ is the
power mean of order $r$ of $K$ p-values and $c_r = (r + 1)^{1/r}$ (read as $e$ at $r = 0$ and as
$1$ at $r = \infty$).

* Proposition 3: for $r \in (-1, \infty]$, every $c_r M_{r,K}$ with $K \ge 2$ is a merging
  function; together, these functions form an asymptotically precise family.
* Proposition 4: for $r \in (-1, \infty)$ and $K \ge 2$, $c_r M_{r,K}$ is precise exactly when
  $r \in [1/(K-1), K-1]$.
* Proposition 5: for $r \ge 1$ and $K \ge 2$, the scaled mean $\min(r + 1, K)^{1/r} M_{r,K}$ is
  precise.

The merging property of $c_r M_{r,K}$ for $r \in (-1, \infty]$ and $K \ge 1$ is proved as
`MathlibExt.Probability.Statistics.MultipleTesting.isMergingFunction_powerMeanFactor_mul_powerMean`,
and the case $r = \infty$ of Proposition 3 as
`MathlibExt.Probability.Statistics.MultipleTesting.isAsymptoticallyPreciseFamily_powerMean_top`.

## References

* [V. Vovk and R. Wang, *Combining p-values via averaging* (Section 3.2, Propositions 3, 4
  and 5)][vovk2019combining].
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.GeneralizedMeanMergingWanted

open Set
open scoped unitInterval
open MathlibExt.Probability.Statistics.MultipleTesting

/-- **Asymptotic precision of the power-mean merging functions** (Vovk and Wang, Proposition 3).
Let $r \in (-1, \infty]$ and let $c_r = (r + 1)^{1/r}$, read as $e$ at $r = 0$ and as $1$ at
$r = \infty$. For $K \ge 2$ let $M_{r,K}$ be the power mean of order $r$ on $[0, 1]^K$:
$M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$ for real $r \ne 0$, computed in
$[0, \infty]$ with $0^c = \infty$ and $\infty^c = 0$ for $c < 0$, $0^c = 0$ for $c > 0$, and
$\infty + x = \infty$; the geometric mean $(p_1 \cdots p_K)^{1/K}$ for $r = 0$; and the maximum
for $r = \infty$. Then the functions $c_r M_{r,K}$, $K \ge 2$, are merging functions, and
their family is asymptotically precise: for every $a \in (0, 1)$, $a\, c_r M_{r,K}$ fails to be a
merging function once $K$ is large enough.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 3)][vovk2019combining]. -/
public theorem_wanted isAsymptoticallyPreciseFamily_powerMeanFactor_mul_powerMean {r : EReal}
    (hr : -1 < r) :
    IsAsymptoticallyPreciseFamily fun K (p : Fin K → I) => powerMeanFactor r * powerMean r p

/-- **Precise power-mean merging functions** (Vovk and Wang, Proposition 4). Let
$r \in (-1, \infty)$, let $K \ge 2$ and let $c_r = (r + 1)^{1/r}$, read as $e$ at $r = 0$. Let
$M_{r,K}$ be the power mean of order $r$ on $[0, 1]^K$:
$M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$ for real $r \ne 0$, computed in
$[0, \infty]$ with $0^c = \infty$ and $\infty^c = 0$ for $c < 0$, $0^c = 0$ for $c > 0$, and
$\infty + x = \infty$, and the geometric mean $(p_1 \cdots p_K)^{1/K}$ for $r = 0$. Then
$c_r M_{r,K}$ is precise exactly when $1/(K-1) \le r \le K - 1$. Here a function $F$ on
$[0, 1]^K$ is precise when, besides being a merging function, it satisfies: for every
$\varepsilon \in (0, 1)$, the supremum of $\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$ over
all random variables $U_1, \dots, U_K$, each uniform on $[0, 1]$, with arbitrary dependence,
equals $\varepsilon$.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 4)][vovk2019combining]. -/
public theorem_wanted isPreciseMergingFunction_powerMeanFactor_mul_powerMean_iff {r : ℝ}
    (hr : -1 < r) {K : ℕ} (hK : 2 ≤ K) :
    IsPreciseMergingFunction (fun p : Fin K → I => powerMeanFactor r * powerMean r p) ↔
      r ∈ Icc (1 / ((K : ℝ) - 1)) ((K : ℝ) - 1)

/-- **Precise power-mean merging functions of order at least one** (Vovk and Wang,
Proposition 5). Let $K \ge 2$ and $r \ge 1$, and let
$M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$ be the power mean of order $r$ on
$[0, 1]^K$. Then $F = \min(r + 1, K)^{1/r} M_{r,K}$ is precise: besides being a merging function,
$F$ satisfies, for every $\varepsilon \in (0, 1)$, that the supremum of
$\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$ over all random variables $U_1, \dots, U_K$, each
uniform on $[0, 1]$, with arbitrary dependence, equals $\varepsilon$.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 5)][vovk2019combining]. -/
public theorem_wanted isPreciseMergingFunction_min_rpow_mul_powerMean {r : ℝ} (hr : 1 ≤ r) {K : ℕ}
    (hK : 2 ≤ K) :
    IsPreciseMergingFunction fun p : Fin K → I => min (r + 1) (K : ℝ) ^ r⁻¹ * powerMean r p

end WantedExt.Probability.Statistics.GeneralizedMeanMergingWanted
