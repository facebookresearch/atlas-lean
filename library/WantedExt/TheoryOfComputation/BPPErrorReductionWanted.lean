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
public import MathlibExt.Combinatorics.RotationMap
public import MathlibExt.Combinatorics.SimpleGraph.ExpanderChernoff
public import Mathlib.Data.Fintype.BigOperators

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

end

@[expose] public section

namespace WantedExt.TheoryOfComputation

open Finset
open MathlibExt.Combinatorics

/-- Given an `r + b t`-bit seed, start at the vertex encoded by its first `r` bits. The vertex at
index `j`, for `0 ≤ j ≤ t`, is reached by following the first `j` successive `b`-bit edge labels
of the supplied rotation map. -/
def expanderCoinWalk {r b : ℕ}
    (G : RotationMap (Fin r → Bool) (Fin b → Bool)) (t : ℕ)
    (ω : Fin (r + b * t) → Bool) : Fin (t + 1) → (Fin r → Bool) :=
  let start : Fin r → Bool := fun i => ω ⟨i.val, by omega⟩
  let labels : Fin t → (Fin b → Bool) := fun j i =>
    ω ⟨r + b * j.val + i.val, by
      have h : b * j.val + b ≤ b * t := by
        simpa only [Nat.mul_succ] using
          Nat.mul_le_mul_left b (Nat.succ_le_of_lt j.isLt)
      omega⟩
  fun j => ((List.ofFn labels).take j.val).foldl
    (fun v label => (G.rot (v, label)).1) start

/-- Majority of the algorithm's answers at all visited vertices, with ties resolved to `true`. -/
def expanderWalkMajority {X : Type*} {r b : ℕ}
    (G : RotationMap (Fin r → Bool) (Fin b → Bool))
    (A : X → (Fin r → Bool) → Bool) (x : X) (t : ℕ)
    (ω : Fin (r + b * t) → Bool) : Bool :=
  decide (t + 1 ≤ 2 * (univ.filter fun j : Fin (t + 1) =>
    A x (expanderCoinWalk G t ω j) = true).card)

/-- **Majority on a spectral walk reduces the error from one third to an inverse power of two.**
There is a positive integer `c` such that for all nonnegative integers `b,r` and every rotation map
on `r`-bit vertices with `b`-bit edge labels and normalized nontrivial spectral norm at most `1/10`,
the following holds. Let `X` be an input type, `L` a Boolean function on `X`, and `A(x;u)` a Boolean
function of the input and an `r`-bit seed. Suppose that on every input at most one third of the
`r`-bit seeds give an answer different from `L(x)`. For every input `x` and nonnegative integer `k`,
at most a `2⁻ᵏ` fraction of the `r + b(c k)`-bit seeds give a majority different from `L(x)` on the
`c k + 1` visits, counting repeated visits and resolving ties to true. The initial `r` bits select
the first vertex and the remaining `c k` blocks select successive edge labels.

Source: R. Impagliazzo and D. Zuckerman, "How to recycle random bits", FOCS (1989),
pp. 248–253, https://doi.org/10.1109/SFCS.1989.63486

Source: S. Hoory, N. Linial, and A. Wigderson,
"Expander graphs and their applications", Bull. Amer. Math. Soc. 43(4) (2006),
Section 3.3.1, https://doi.org/10.1090/S0273-0979-06-01126-8. -/
theorem_wanted bpp_error_reduction_via_expander_walks :
    ∃ c : ℕ, 0 < c ∧ ∀ (b r : ℕ)
      (G : RotationMap (Fin r → Bool) (Fin b → Bool)),
      G.IsNDLambdaGraph (1 / 10) →
      ∀ (X : Type) (A : X → (Fin r → Bool) → Bool) (L : X → Bool),
        (∀ x, ((univ.filter fun ω : Fin r → Bool => A x ω ≠ L x).card : ℝ) /
          (2 : ℝ) ^ r ≤ 1 / 3) →
        ∀ (x : X) (k : ℕ),
          ((univ.filter fun ω : Fin (r + b * (c * k)) → Bool =>
            expanderWalkMajority G A x (c * k) ω ≠ L x).card : ℝ) /
              (2 : ℝ) ^ (r + b * (c * k)) ≤ 1 / (2 : ℝ) ^ k

end WantedExt.TheoryOfComputation
