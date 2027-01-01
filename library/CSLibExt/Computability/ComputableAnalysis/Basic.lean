/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.UnitInterval

/-!
# Computable sequences of reals and computable continuous functions on the unit interval

A sequence of reals is computable when one algorithm approximates each term by rationals to any
requested precision. A real-valued function on $[0, 1]$ is computable continuous when it maps
computable sequences to computable sequences and has an effective modulus of uniform continuity;
a sequence of such functions is computable when both conditions hold uniformly in the index.

Conventions: algorithms are Mathlib's computable functions (`Computable`, `Computable₂`), with
Mathlib's encoding of the rationals; positive integers are natural numbers with a positivity
condition. No accuracy bound applies at precision $0$ and no positivity condition to a modulus
there, but every algorithm must be computable on all its arguments, including precision $0$;
the index $0$ of a sequence of reals counts like any other, while a sequence of functions is
constrained only from $N = 1$.

## Main definitions

* `Cslib.ComputableAnalysis.IsComputableSeq`: computable sequences of reals.
* `Cslib.ComputableAnalysis.IsComputableContinuous`: computable continuous functions on $[0, 1]$.
* `Cslib.ComputableAnalysis.IsComputableContinuousSeq`: computable sequences of computable
  continuous functions on $[0, 1]$.

## References

* [H. Boche, R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and
  non-approximability of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and
  §2.2, Theorem 10 and the second remark following its proof, pp. 9–10)][boche2020shannon]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.ComputableAnalysis

/-- **Computable sequence of reals.** A sequence $(x_j)_{j \in \mathbb N}$ of reals is computable
when one algorithm, given an index $j$ and a positive integer $k$, outputs a rational number
within $2^{-k}$ of $x_j$: there is a computable $q : \mathbb N \to \mathbb N \to \mathbb Q$ with
$|x_j - q(j, k)| \le 2^{-k}$ for every $j$ and every $k \ge 1$.

Conventions: "computable" is Mathlib's `Computable₂`, with Mathlib's encoding of the rationals;
"within" means at distance at most; the index $j$ ranges over all of $\mathbb N$, including $0$;
no accuracy bound applies at precision $0$, but $q$, including its values $q(j, 0)$, must be
computable.

Source: as defined on the repository page
`graph/roadmap/InformationTheory/channel-coding/computability-of-channel-capacity/`
`effective-uniform-convergence-of-monotone-computable-functions.md`, which credits [H. Boche,
R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and non-approximability
of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and §2.2, Theorem 10 and the
second remark following its proof, pp. 9–10)][boche2020shannon] (not read; unverified). -/
def IsComputableSeq (x : ℕ → ℝ) : Prop :=
  ∃ q : ℕ → ℕ → ℚ, Computable₂ q ∧ ∀ j k, 0 < k → |x j - q j k| ≤ (1 / 2 : ℝ) ^ k

/-- **Computable continuous function on the unit interval.** A function
$U : [0, 1] \to \mathbb R$ is computable continuous when it maps every computable sequence
$(x_j)$ in $[0, 1]$ to a computable sequence $(U(x_j))$, and it has an effective modulus of
uniform continuity: a computable function $d$ from positive integers to positive integers such
that for every $k \ge 1$ and all $x, y \in [0, 1]$, $|x - y| \le 1/d(k)$ implies
$|U(x) - U(y)| \le 2^{-k}$.

Conventions: computable sequences are `IsComputableSeq`; $d$ is a computable function from
$\mathbb N$ to $\mathbb N$ that is positive at every positive argument; no condition applies to
the value $d(0)$, but $d$, including that value, must be computable.

Source: as defined on the repository page
`graph/roadmap/InformationTheory/channel-coding/computability-of-channel-capacity/`
`effective-uniform-convergence-of-monotone-computable-functions.md`, which credits [H. Boche,
R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and non-approximability
of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and §2.2, Theorem 10 and the
second remark following its proof, pp. 9–10)][boche2020shannon] (not read; unverified). -/
def IsComputableContinuous (U : unitInterval → ℝ) : Prop :=
  (∀ x : ℕ → unitInterval, IsComputableSeq (fun j => (x j : ℝ)) →
      IsComputableSeq fun j => U (x j)) ∧
    ∃ d : ℕ → ℕ, Computable d ∧ ∀ k, 0 < k → 0 < d k ∧
      ∀ x y : unitInterval, |(x : ℝ) - y| ≤ 1 / (d k : ℝ) → |U x - U y| ≤ (1 / 2 : ℝ) ^ k

/-- **Computable sequence of computable continuous functions on the unit interval.** A sequence
$(U_N)_{N \ge 1}$ of functions $[0, 1] \to \mathbb R$ is a computable sequence of computable
continuous functions when the two conditions of computable continuity hold uniformly in $N$: for
every computable sequence $(x_j)$ in $[0, 1]$, one algorithm, given $N \ge 1$, an index $j$ and
a positive integer $k$, outputs a rational number within $2^{-k}$ of $U_N(x_j)$; and one
computable function $d$ satisfies, for all $N, k \ge 1$ and all $x, y \in [0, 1]$, that
$|x - y| \le 1/d(N, k)$ implies $|U_N(x) - U_N(y)| \le 2^{-k}$, with $d(N, k)$ a positive
integer.

Conventions: the sequence is indexed by $\mathbb N$ and only the terms $U_N$ with $N \ge 1$ are
constrained; the algorithm is a computable $q : \mathbb N \to \mathbb N \to \mathbb N \to
\mathbb Q$ with $|U_N(x_j) - q(N, j, k)| \le 2^{-k}$ for $N, k \ge 1$; no condition applies at
$N = 0$ or $k = 0$, but $q$ and $d$, including those values, must be computable; computable
sequences are `IsComputableSeq`.

Source: as defined on the repository page
`graph/roadmap/InformationTheory/channel-coding/computability-of-channel-capacity/`
`effective-uniform-convergence-of-monotone-computable-functions.md`, which credits [H. Boche,
R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and non-approximability
of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and §2.2, Theorem 10 and the
second remark following its proof, pp. 9–10)][boche2020shannon] (not read; unverified). -/
def IsComputableContinuousSeq (U : ℕ → unitInterval → ℝ) : Prop :=
  (∀ x : ℕ → unitInterval, IsComputableSeq (fun j => (x j : ℝ)) →
      ∃ q : ℕ → ℕ → ℕ → ℚ, Computable (fun p : ℕ × ℕ × ℕ => q p.1 p.2.1 p.2.2) ∧
        ∀ N j k, 1 ≤ N → 0 < k → |U N (x j) - q N j k| ≤ (1 / 2 : ℝ) ^ k) ∧
    ∃ d : ℕ → ℕ → ℕ, Computable₂ d ∧ ∀ N k, 1 ≤ N → 0 < k → 0 < d N k ∧
      ∀ x y : unitInterval, |(x : ℝ) - y| ≤ 1 / (d N k : ℝ) →
        |U N x - U N y| ≤ (1 / 2 : ℝ) ^ k

end Cslib.ComputableAnalysis
