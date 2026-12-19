/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.RamanujanFiveDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs

/-!
# `[j, k]`-overpartitions with even parts distinct (Harishkumar, Menezes, Mahadeva Naika)

Statements from Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika,
*On [j, k]-Overpartitions with Even Parts Distinct*, INTEGERS 25 (2025), Article A69.

The statement `MetaMathlibExt.qPochhammerInf_seven_dissection` is proved in
`MathlibExt.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection`. There, in the
paper's notation `f_k = (q^k; q^k)_∞` is written `qPochhammerInfRaw (q^k) (q^k)`, and `f(a, b)` is
Ramanujan's general theta function, written `ramanujanThetaRaw a b`. For `‖q‖ < 1` every product
and theta series in that statement converges, so the raw values are the classical ones.

The remaining statements are identities and congruences of integer power series, with
`f_k = qEulerProduct k`, written `𝔣 k`. `ped_{j,k}(n)` counts the `[j, k]`-overpartitions of `n`
with even parts distinct (even parts distinct; the first occurrence of each distinct part
congruent to `j` modulo `k` may be overlined). Its generating function is the paper's (2),
`∑ ped_{j,k}(n) q^n = (q^4; q^4)_∞ (-q^j; q^k)_∞ / (q; q)_∞`; for `(j, k) = (9, 9)` and `(9, 18)`
this is `f_4 f_18 / (f_1 f_9)` and `f_4 f_18^2 / (f_1 f_9 f_36)`, and `ped_{9,9}`, `ped_{9,18}`
are defined as the coefficients of these quotients in `ℤ⟦X⟧` (the denominators have constant
coefficient `1`). Quotients of `f_k` are stated with denominators cleared, and a congruence
between generating functions is stated coefficientwise.

The definitions of `ped_{9,9}`, `ped_{9,18}`, Chan's matrix and the cubic coefficient vectors,
with their proved identities and values, are in
`MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs`.
-/

open PowerSeries

namespace MetaMathlibExt

open MetaMathlibExt.QPochhammer

@[expose] public section


local notation "𝔣" => qEulerProduct

/-- **Congruences modulo 32 for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then for all
natural numbers $\alpha$, $\beta$ and $n$ the following congruences modulo $32$ hold, where
every division is exact.

(18) The coefficient of $q^n$ in
$f_2^2 \sum_{m \ge 0} \mathrm{ped}_{9,9}(3^{4\alpha+2} m + (3^{4\alpha+2} - 1)/2) q^m$ is congruent
to the coefficient of $q^n$ in $4 f_1^3 f_3 f_4 f_6 + 16 q f_2^2 f_6^6$. This is the source's
congruence $\sum_{m \ge 0} \mathrm{ped}_{9,9}(3^{4\alpha+2} m + (3^{4\alpha+2} - 1)/2) q^m \equiv
4 f_1^3 f_3 f_4 f_6 / f_2^2 + 16 q f_6^6$ multiplied by $f_2^2$.

(19) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+6} n + (19 \cdot 3^{4\alpha+5} - 1)/2) \equiv
\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} n + (19 \cdot 3^{4\alpha+3} - 1)/2)$.

(20) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta} n +
(19 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$16 f_1 f_6^3$.

(21) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta+1} (5n + i) +
(23 \cdot 3^{4\alpha+3} \cdot 5^{2\beta+1} - 1)/2) \equiv 0$ for $i \in \{0, 1, 2, 4\}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 1 (`integers-2025-A69-thm-1`). -/
public theorem_wanted pedNineNine_congruences_mod_thirtyTwo (α β n : ℕ) :
    coeff n (𝔣 2 ^ 2 *
        PowerSeries.mk fun m => pedNineNine (3 ^ (4 * α + 2) * m + (3 ^ (4 * α + 2) - 1) / 2)) ≡
      coeff n (4 * 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 4 * 𝔣 6 + 16 * X * 𝔣 2 ^ 2 * 𝔣 6 ^ 6) [ZMOD 32] ∧
    pedNineNine (4 * 3 ^ (4 * α + 6) * n + (19 * 3 ^ (4 * α + 5) - 1) / 2) ≡
      pedNineNine (4 * 3 ^ (4 * α + 4) * n + (19 * 3 ^ (4 * α + 3) - 1) / 2) [ZMOD 32] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β) * n +
      (19 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) - 1) / 2)
      ≡ coeff n (16 * 𝔣 1 * 𝔣 6 ^ 3) [ZMOD 32] ∧
    ∀ i ∈ ({0, 1, 2, 4} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (23 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) - 1) / 2) ≡ 0 [ZMOD 32]

/-- **Congruences modulo 16 for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then for all
natural numbers $\alpha$, $\beta$, $\gamma$ and $n$ the following congruences modulo $16$ hold,
where every division is exact.

(49) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+6} n + (13 \cdot 3^{4\alpha+5} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} n + (13 \cdot 3^{4\alpha+3} - 1)/2) \equiv 0$.

(50) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+6} n + (7 \cdot 3^{4\alpha+5} - 1)/2) \equiv
\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} n + (7 \cdot 3^{4\alpha+3} - 1)/2)$.

(51) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+5} n + (11 \cdot 3^{4\alpha+4} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+3} n + (11 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(52) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+6} n + (11 \cdot 3^{4\alpha+5} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+4} n + (11 \cdot 3^{4\alpha+3} - 1)/2) \equiv 0$.

(53) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta} n +
(7 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^7$.

(54) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+3} \cdot 5^{2\beta+1} - 1)/2) \equiv 0$ for $i \in \{0, 2, 3, 4\}$.

(55) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+2} \cdot 7^{2\gamma} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^5$.

(56) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+2} \cdot 7^{2\gamma+1} - 1)/2) \equiv 0$ for $j \in \{0, 2, 3, 4, 5, 6\}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 2 (`integers-2025-A69-thm-2`). -/
public theorem_wanted pedNineNine_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineNine (4 * 3 ^ (4 * α + 6) * n + (13 * 3 ^ (4 * α + 5) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * n + (13 * 3 ^ (4 * α + 3) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 6) * n + (7 * 3 ^ (4 * α + 5) - 1) / 2) ≡
      pedNineNine (4 * 3 ^ (4 * α + 4) * n + (7 * 3 ^ (4 * α + 3) - 1) / 2) [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 5) * n + (11 * 3 ^ (4 * α + 4) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 3) * n + (11 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 6) * n + (11 * 3 ^ (4 * α + 5) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 4) * n + (11 * 3 ^ (4 * α + 3) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β) * n +
      (7 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 7) [ZMOD 16] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) - 1) / 2) ≡ 0 [ZMOD 16]) ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) * n +
      (5 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    ∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ + 1) - 1) / 2) ≡ 0 [ZMOD 16]

/-- **Further congruences modulo 16 for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then for all
natural numbers $\alpha$, $\beta$, $\gamma$ and $n$ the following congruences modulo $16$ hold,
where every division is exact.

(58) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} n + (13 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(59) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} n + (19 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(60) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} n +
(7 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^7$.

(61) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+2} \cdot 5^{2\beta+1} - 1)/2) \equiv 0$ for $i \in \{0, 2, 3, 4\}$.

(62) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+5} n + (13 \cdot 3^{4\alpha+4} - 1)/2) \equiv 0$.

(63) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+5} n + (7 \cdot 3^{4\alpha+4} - 1)/2) \equiv
\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+3} n + (7 \cdot 3^{4\alpha+2} - 1)/2)$.

(64) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^5$.

(65) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma+1} - 1)/2) \equiv 0$ for $j \in \{0, 2, 3, 4, 5, 6\}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 3 (`integers-2025-A69-thm-3`). -/
public theorem_wanted pedNineNine_more_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineNine (4 * 3 ^ (4 * α + 3) * n + (13 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * n + (19 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n +
      (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 7) [ZMOD 16] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) - 1) / 2) ≡ 0 [ZMOD 16]) ∧
    pedNineNine (4 * 3 ^ (4 * α + 5) * n + (13 * 3 ^ (4 * α + 4) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 5) * n + (7 * 3 ^ (4 * α + 4) - 1) / 2) ≡
      pedNineNine (2 * 3 ^ (4 * α + 3) * n + (7 * 3 ^ (4 * α + 2) - 1) / 2) [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ) * n +
      (5 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    ∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) - 1) / 2) ≡ 0 [ZMOD 16]

/-- **Congruences modulo 64 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha \ge 0$ the following hold modulo $64$, where the
statements about single values hold for every $n \ge 0$:
(73) $f_2^2 \sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{4\alpha+2} n + (3^{4\alpha+3} + 1)/4\bigr)
q^n \equiv 12 f_1^4 f_3^6$;
(74) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+5} n + (7 \cdot 3^{4\alpha+4} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+3} n + (7 \cdot 3^{4\alpha+2} + 1)/4\bigr)$;
(75) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+5} n + (11 \cdot 3^{4\alpha+4} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+3} n + (11 \cdot 3^{4\alpha+2} + 1)/4\bigr)$;
(76) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+6} n + (5 \cdot 3^{4\alpha+5} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+4} n + (5 \cdot 3^{4\alpha+3} + 1)/4\bigr)$.
All divisions by $4$ are exact.

The paper states (73) with $12 f_1^4 f_3^6 / f_2^2$ on the right; here $f_2^2$ is cleared.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 4 (`integers-2025-A69-thm-4`). -/
public theorem_wanted pedNineEighteen_congruences_mod_sixtyFour (α n : ℕ) :
    coeff n (𝔣 2 ^ 2 *
        PowerSeries.mk fun m => pedNineEighteen (3 ^ (4 * α + 2) * m + (3 ^ (4 * α + 3) + 1) / 4)) ≡
      coeff n (12 * 𝔣 1 ^ 4 * 𝔣 3 ^ 6) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 5) * n + (7 * 3 ^ (4 * α + 4) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 3) * n + (7 * 3 ^ (4 * α + 2) + 1) / 4) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 5) * n + (11 * 3 ^ (4 * α + 4) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 3) * n + (11 * 3 ^ (4 * α + 2) + 1) / 4) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 6) * n + (5 * 3 ^ (4 * α + 5) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 4) * n + (5 * 3 ^ (4 * α + 3) + 1) / 4) [ZMOD 64]

/-- **Congruences modulo 32 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha, \beta \ge 0$ the following hold modulo $32$, where
the statements about single values hold for every $n \ge 0$:
(94) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+6} n + (3^{4\alpha+5} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+4} n + (3^{4\alpha+3} + 1)/4\bigr)$;
(95) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(7 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_1^7$;
(96) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $i \in \{0, 2, 3, 4\}$;
(97) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(19 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_1 f_6^3$;
(98) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + j) +
(23 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $j \in \{0, 1, 2, 4\}$;
(99) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} n + (23 \cdot 3^{4\alpha+2} + 1)/4\bigr)
\equiv 0$;
(100) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(11 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_2 f_3^3$;
(101) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + k) +
(7 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $k \in \{0, 1, 3, 4\}$.
All divisions by $4$ are exact.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 5 (`integers-2025-A69-thm-5`). -/
public theorem_wanted pedNineEighteen_congruences_mod_thirtyTwo (α β n : ℕ) :
    pedNineEighteen (3 ^ (4 * α + 6) * n + (3 ^ (4 * α + 5) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) [ZMOD 32] ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 1 ^ 7) [ZMOD 32] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]) ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 1 * 𝔣 6 ^ 3) [ZMOD 32] ∧
    (∀ j ∈ ({0, 1, 2, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + j) +
        (23 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]) ∧
    pedNineEighteen (2 * 3 ^ (4 * α + 3) * n + (23 * 3 ^ (4 * α + 2) + 1) / 4) ≡ 0 [ZMOD 32] ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 2 * 𝔣 3 ^ 3) [ZMOD 32] ∧
    ∀ k ∈ ({0, 1, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + k) +
        (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]

/-- **Congruences modulo 16 and 8 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha, \beta, \gamma \ge 0$ the following hold, where the
statements about single values hold for every $n \ge 0$:
(105) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 5^{2\beta} n +
(13 \cdot 3^{4\alpha+3} 5^{2\beta} + 1)/4\bigr) q^n \equiv 8 f_1^{13} \pmod{16}$;
(106) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 5^{2\beta+1} (5n + i) +
(17 \cdot 3^{4\alpha+3} 5^{2\beta+1} + 1)/4\bigr) \equiv 0 \pmod{16}$ for $i \in \{0, 1, 3, 4\}$;
(107) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+3} 7^{2\gamma} + 1)/4\bigr) q^n \equiv 8 f_1^5 \pmod{16}$;
(108) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+3} 7^{2\gamma+1} + 1)/4\bigr) \equiv 0 \pmod{16}$ for
$j \in \{0, 2, 3, 4, 5, 6\}$;
(109) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+4} n + (3^{4\alpha+3} + 1)/4\bigr)$ is congruent
to $4$ modulo $8$ if $n = m(3m-1)/2$ for some integer $m$ (a generalized pentagonal number), and
to $0$ modulo $8$ otherwise.
All divisions by $4$ are exact.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 6 (`integers-2025-A69-thm-6`). -/
public theorem_wanted pedNineEighteen_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineEighteen
        (2 * 3 ^ (4 * α + 4) * 5 ^ (2 * β) * n + (13 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (8 * 𝔣 1 ^ 13) [ZMOD 16] ∧
    (∀ i ∈ ({0, 1, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (17 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 16]) ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ) * n + (5 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) + 1) / 4)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    (∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) + 1) / 4) ≡ 0 [ZMOD 16]) ∧
    ((∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)) →
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) ≡ 4 [ZMOD 8]) ∧
    ((¬ ∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)) →
      pedNineEighteen (2 * 3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) ≡ 0 [ZMOD 8])

/-- **Congruences modulo 9 and 27 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct. For every $n \ge 0$, $\mathrm{ped}_{9,18}(27n + 16)$ and $\mathrm{ped}_{9,18}(27n + 25)$
are divisible by $9$, and $\mathrm{ped}_{9,18}(243n + 142)$, $\mathrm{ped}_{9,18}(243n + 223)$ and
$\mathrm{ped}_{9,18}(729n + 547)$ are divisible by $27$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 7 (`integers-2025-A69-thm-7`). -/
public theorem_wanted pedNineEighteen_congruences_mod_nine_twentySeven (n : ℕ) :
    pedNineEighteen (27 * n + 16) ≡ 0 [ZMOD 9] ∧ pedNineEighteen (27 * n + 25) ≡ 0 [ZMOD 9] ∧
      pedNineEighteen (243 * n + 142) ≡ 0 [ZMOD 27] ∧
      pedNineEighteen (243 * n + 223) ≡ 0 [ZMOD 27] ∧
      pedNineEighteen (729 * n + 547) ≡ 0 [ZMOD 27]

/-- **Congruences modulo 27 for [9, 18]-overpartitions from the cubic coefficient vectors.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, let
$X_\alpha = (x_{\alpha,1}, x_{\alpha,2}, \dots)$ be the coefficient vectors built from Chan's
matrix, and read congruences between integer power series in $q$ coefficientwise. For all
$\alpha \ge 0$, modulo $27$,
(124) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{2\alpha+5} n + (3^{2\alpha+5} + 1)/4\bigr) q^n
\equiv 9 \sum_{i=1}^{3^{2\alpha}} x_{2\alpha,i} \, q^{i-1}
\left(\frac{f_3 f_6}{f_1 f_2}\right)^{4i-3}$ and
(125) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{2\alpha+6} n + (3^{2\alpha+7} + 1)/4\bigr) q^n
\equiv 9 \sum_{i=1}^{3^{2\alpha+1}} x_{2\alpha+1,i} \, q^{i-1}
\left(\frac{f_3 f_6}{f_1 f_2}\right)^{4i-1}$.
All divisions by $4$ are exact, and $f_1 f_2$ is invertible as a power series because its
constant term is $1$.

The quotient $f_3 f_6 / (f_1 f_2)$ is the generating function of 3-regular cubic partitions.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 8 (`integers-2025-A69-thm-8`). -/
public theorem_wanted pedNineEighteen_cubicCoeffVector_congruences (α n : ℕ) :
    pedNineEighteen (3 ^ (2 * α + 5) * n + (3 ^ (2 * α + 5) + 1) / 4) ≡
      coeff n (9 * ∑ i ∈ Finset.range (3 ^ (2 * α)), (cubicCoeffVector (2 * α) i : ℤ⟦X⟧) *
        X ^ i * (𝔣 3 * 𝔣 6) ^ (4 * i + 1) * invOfUnit ((𝔣 1 * 𝔣 2) ^ (4 * i + 1)) 1) [ZMOD 27] ∧
    pedNineEighteen (3 ^ (2 * α + 6) * n + (3 ^ (2 * α + 7) + 1) / 4) ≡
      coeff n (9 * ∑ i ∈ Finset.range (3 ^ (2 * α + 1)),
        (cubicCoeffVector (2 * α + 1) i : ℤ⟦X⟧) * X ^ i * (𝔣 3 * 𝔣 6) ^ (4 * i + 3) *
          invOfUnit ((𝔣 1 * 𝔣 2) ^ (4 * i + 3)) 1) [ZMOD 27]

end

end MetaMathlibExt
