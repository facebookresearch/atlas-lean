/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Error reduction for BPP -/

public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **Error reduction for BPP.** A polynomial-time probabilistic machine is given, as in the class
BPP, by a polynomial $s$ and a polynomial-time computable function $R$ from pairs of bitstrings to
booleans: on input $x$ it draws a uniformly random bitstring $r$ of length $s(|x|)$ and outputs
$R(x, r)$. For a decision problem $L$, its probability of answering $L(x)$ on input $x$ is the
fraction of the bitstrings $r$ of length $s(|x|)$ with $R(x, r) = L(x)$. A decision problem $L$
belongs to BPP when some such machine answers $L(x)$ with probability at least $2/3$ on every
input $x$, that is, with error at most $1/3$.

The source below states that if a polynomial-time probabilistic machine answers $L(x)$ with
probability at least $1/2 + 1/p(|x|)$ on every input $x$, for a polynomial $p$ with $p(n) \ge 2$
for all $n$, then for every constant $d > 0$ some polynomial-time probabilistic machine answers
$L(x)$ with probability at least $1 - 2^{-|x|^d}$ on every input $x$; in particular, the error
$1/3$ in the definition of BPP can be replaced by $2^{-|x|^d}$ for any constant $d > 0$, or by any
constant in $(0, 1/2)$.

Replacing the error is read as an equality of classes: a decision problem $L$ belongs to BPP if
and only if some polynomial-time probabilistic machine answers $L(x)$ with probability at least
$1 - 2^{-|x|^d}$ on every input $x$, and, for each real $\varepsilon$ with
$0 < \varepsilon < 1/2$, if and only if some such machine answers $L(x)$ with probability at least
$1 - \varepsilon$ on every input $x$. Polynomials have natural-number coefficients, as in the class
BPP. The constant $d$ is a real number, and $|x|^d$ is a real power.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of
2007-01-08, Theorem 7.10)][arora2007complexity] (not read; unverified). -/
public theorem_wanted bpp_error_reduction :
    (∀ (L : DecisionProblem) (p s : Polynomial ℕ), (∀ n, 2 ≤ p.eval n) →
      ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
      (∀ x : List Bool,
        1 / 2 + 1 / ((p.eval x.length : ℕ) : ℝ) ≤
          (Set.ncard {r : Fin (s.eval x.length) → Bool | R (x, List.ofFn r) = L x} : ℝ) /
            (2 : ℝ) ^ (s.eval x.length)) →
      ∀ d : ℝ, 0 < d →
      ∃ (s' : Polynomial ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' ∧
        ∀ x : List Bool,
          1 - (2 : ℝ) ^ (-((x.length : ℝ) ^ d)) ≤
            (Set.ncard {r : Fin (s'.eval x.length) → Bool | R' (x, List.ofFn r) = L x} : ℝ) /
              (2 : ℝ) ^ (s'.eval x.length)) ∧
    (∀ d : ℝ, 0 < d → ∀ L : DecisionProblem, L ∈ BPP ↔
      ∃ (s : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
        ∀ x : List Bool, 1 - (2 : ℝ) ^ (-((x.length : ℝ) ^ d)) ≤
          (Set.ncard {r : Fin (s.eval x.length) → Bool | R (x, List.ofFn r) = L x} : ℝ) /
            (2 : ℝ) ^ (s.eval x.length)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ L : DecisionProblem, L ∈ BPP ↔
      ∃ (s : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
        ∀ x : List Bool, 1 - ε ≤
          (Set.ncard {r : Fin (s.eval x.length) → Bool | R (x, List.ofFn r) = L x} : ℝ) /
            (2 : ℝ) ^ (s.eval x.length)

end Cslib.Complexity.Classes
