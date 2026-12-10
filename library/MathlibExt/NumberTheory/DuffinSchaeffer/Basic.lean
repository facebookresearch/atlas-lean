/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaefferConjecture.lean` (leanprover/lean-eval),
problem `annals_duffin_schaeffer_conjecture` at commit 38361be884302c7edce1908c4aef8296eb2cb27e.
Copyright 2026 Lean FRO, LLC.
Authors: Katerina Hristova, Kevin Buzzard
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The set `𝒜`, the convergence exponent `s_inf` and the statement `Theorem1Statement` are adapted
from this source.
-/

module

public import MathlibExt.NumberTheory.CatlinConvergence
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Duffin–Schaeffer conjecture: basic definitions and the proof's interfaces

This file collects the objects shared by the proof of the Duffin–Schaeffer conjecture
(D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307), following the reduction of their Section 5 and the simplified proof of the
second moment bound by M. Hauke-Treuer, S. Vazquez and A. Walker (*Proving the Duffin–Schaeffer
conjecture without GCD graphs*, arXiv:2404.15123v2).

* `𝒜 ψ` and `s_inf ψ` are the set and the exponent of Koukoulopoulos–Maynard Theorem 1 and
  Corollary 3.
* `approxSet ψ q` is the set $\mathcal{A}_q$ of their (1.3) and `limsupSet ψ` its limsup.
* `OverlapEstimate` states a corrected form of their Lemma 5.3 (indicator
  $2M(q, r) \ge \gcd(q, r)$), `LargeValuesStatement` and `SecondMomentBound` their Lemma 5.2 and
  Proposition 5.4; `DSCore` is Theorem 1 for `ψ : ℕ → ℝ`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal MeasureTheory
open scoped Nat

/-- **The set $\mathcal{A}$ of the Duffin–Schaeffer conjecture.** For a function $\psi$ from the
positive integers to the nonnegative reals, $\mathcal{A}(\psi)$ is the set of real numbers
$\alpha \in [0, 1]$ for which inequality (1.7), $|\alpha - a/q| \le \psi(q)/q$, has infinitely
many solutions $(a, q)$ with $a$ a natural number, $q$ a positive integer and $\gcd(a, q) = 1$. -/
def 𝒜 (ψ : ℕ+ → ℝ≥0) : Set ℝ :=
  {α ∈ Set.Icc 0 1 | {(a, q) : ℕ × ℕ+ | Nat.Coprime a q ∧ inequality_1_7 ψ α a q}.Infinite}

/-- **The convergence exponent $s(\psi)$.** For a function $\psi$ from the positive integers to
the nonnegative reals, $s(\psi)$ is the infimum, taken in the nonnegative reals, of the set of
real numbers $\beta \ge 0$ for which the series $\sum_{q \ge 1} \varphi(q) (\psi(q)/q)^{\beta}$
converges, where $\varphi$ is Euler's totient function. If there is no such $\beta$, then
$s(\psi) = 0$. -/
noncomputable def s_inf (ψ : ℕ+ → ℝ≥0) : ℝ≥0 :=
  sInf {β | Summable fun q : ℕ+ ↦ φ q * (ψ q / q) ^ β.1}

/-- **Statement of Koukoulopoulos–Maynard Theorem 1.** For every function $\psi$ from the positive
integers to the nonnegative reals such that $\sum_{q \ge 1} \psi(q)\varphi(q)/q$ diverges, the set
$\mathcal{A}(\psi)$ is a Borel set of Lebesgue measure $1$. -/
def Theorem1Statement : Prop :=
  ∀ ψ : ℕ+ → ℝ≥0, ¬ Summable (fun q ↦ (ψ q * φ q) / q) →
    MeasurableSet (𝒜 ψ) ∧ volume (𝒜 ψ) = 1

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory

/-- **The set $\mathcal{A}_q$.** For $\psi : \mathbb{N} \to \mathbb{R}$ and a natural number $q$,
$\mathcal{A}_q(\psi) = [0, 1] \cap \bigcup_{0 \le a \le q,\ \gcd(a, q) = 1}
[a/q - \psi(q)/q,\ a/q + \psi(q)/q]$. It is empty for $q = 0$. This is Koukoulopoulos–Maynard's
(1.3) except that it also allows $a = 0$, which changes only $\mathcal{A}_1$. -/
noncomputable def approxSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Set.Icc 0 1 ∩
    ⋃ a ∈ (Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q),
      Metric.closedBall ((a : ℝ) / q) (ψ q / q)

/-- **The limsup set $\mathcal{A}$.** The set of real numbers lying in $\mathcal{A}_q(\psi)$ for
infinitely many natural numbers $q$. -/
def limsupSet (ψ : ℕ → ℝ) : Set ℝ :=
  {α | {q : ℕ | α ∈ approxSet ψ q}.Infinite}

/-- **The quantity $M(q, r)$.** $M(q, r) = \max(r\psi(q), q\psi(r))$. -/
noncomputable def overlapM (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  max (r * ψ q) (q * ψ r)

/-- **The integer $qr/\gcd(q, r)^2$.** -/
def coreQuot (q r : ℕ) : ℕ :=
  q * r / Nat.gcd q r ^ 2

/-- **The prime sum $L_t(a, b)$.** $L_t(a, b) = \sum_{p \mid ab/\gcd(a,b)^2,\ p \ge t} 1/p$, the sum
over primes $p$. -/
noncomputable def primeSumL (t : ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ (coreQuot a b).primeFactors.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), (1 : ℝ) / p

/-- **The Pollington–Vaughan product.** $P(q, r) = \prod (1 + 1/p)$ over the primes
$p \mid qr/\gcd(q,r)^2$ with $p > M(q, r)/\gcd(q, r)$. -/
noncomputable def pvProduct (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∏ p ∈ (coreQuot q r).primeFactors.filter
      (fun p : ℕ ↦ overlapM ψ q r / Nat.gcd q r < (p : ℝ)),
    (1 + (1 : ℝ) / p)

/-- **Statement of the Pollington–Vaughan overlap estimate** (a corrected form of
Koukoulopoulos–Maynard Lemma 5.3, with the indicator $2M(q, r) \ge \gcd(q, r)$).
There is an absolute constant $K$ such that for every $\psi : \mathbb{N} \to [0, 1/2]$ and all
distinct positive integers $q, r$,
$\lambda(\mathcal{A}_q \cap \mathcal{A}_r) \le K \lambda(\mathcal{A}_q)\lambda(\mathcal{A}_r)
(1 + \mathbf{1}_{2M(q,r) \ge \gcd(q,r)} P(q, r))$.

The indicator uses $2M(q, r)$: the sets can meet as soon as $2M(q, r) \ge \gcd(q, r)$, and the
version with $M(q, r) \ge \gcd(q, r)$ printed in Lemma 5.3 fails for $q$ a primorial,
$r = q + 1$, $\psi(q) = 0.9/r$, $\psi(r) = 0.9/q$. -/
def OverlapEstimate : Prop :=
  ∃ K : ℝ, ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) →
    ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r →
      (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
        K * (volume (approxSet ψ q)).toReal * (volume (approxSet ψ r)).toReal *
          (1 + if (Nat.gcd q r : ℝ) ≤ 2 * overlapM ψ q r then pvProduct ψ q r else 0)

/-- **Statement of the Duffin–Schaeffer conjecture for large values** (Koukoulopoulos–Maynard
Lemma 5.2, after Pollington and Vaughan). If every value of $\psi : \mathbb{N} \to \mathbb{R}$ is
$0$ or at least $1/2$, and $\sum_q \psi(q)\varphi(q)/q$ diverges, then the limsup set has measure
$1$. -/
def LargeValuesStatement : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q, ψ q = 0 ∨ 1 / 2 ≤ ψ q) →
    ¬ Summable (fun q ↦ ψ q * Nat.totient q / q) → volume (limsupSet ψ) = 1

/-- **Statement of the second moment bound** (Koukoulopoulos–Maynard Proposition 5.4). There is an
absolute constant $K$ such that, for every $\psi : \mathbb{N} \to [0, 1/2]$, all integers
$1 \le X \le Y$ with $1 \le \sum_{X \le q \le Y} \psi(q)\varphi(q)/q \le 2$ and every real
$t \ge 1$, the sum of $\frac{\varphi(v)\psi(v)}{v}\cdot\frac{\varphi(w)\psi(w)}{w}$ over the pairs
$(v, w) \in [X, Y]^2$ with $\gcd(v, w) \ge M(v, w)/t$ and $L_t(v, w) \ge 10$ is at most $K/t$.

The hypotheses $\psi \le 1/2$ and $\sum_{X \le q \le Y} \psi(q)\varphi(q)/q \ge 1$ are
Koukoulopoulos–Maynard's; `secondMomentBound_of_nonneg` proves the bound without them. -/
def SecondMomentBound : Prop :=
  ∃ K : ℝ, ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) →
    ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
      1 ≤ ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q →
      ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q ≤ 2 →
      ∀ t : ℝ, 1 ≤ t →
        ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
          (if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
            (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) ≤ K / t

/-- **Statement of Koukoulopoulos–Maynard Theorem 1 for $\psi : \mathbb{N} \to \mathbb{R}$.** If
$\psi \ge 0$ and $\sum_q \psi(q)\varphi(q)/q$ diverges, the limsup set has measure $1$. -/
def DSCore : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) →
    ¬ Summable (fun q ↦ ψ q * Nat.totient q / q) → volume (limsupSet ψ) = 1

end MathlibExt.NumberTheory.DuffinSchaeffer
