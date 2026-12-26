/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Kolmogorov.Basic
public import Mathlib.Data.Nat.Dist

@[expose] public section

set_option autoImplicit false

namespace Cslib.Kolmogorov

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

-- A single pair of algorithms must work for every admissible oracle. Clipping the
-- natural answers keeps the postprocessing input polynomial even for huge tolerances.
-- A cap above K exists by K_le_length_add; clipping to it preserves admissibility.
def HonestReduction (L : DecisionProblem) (oracles : Set (List Bool → ℕ))
    (p : Polynomial ℕ) : Prop :=
  ∃ coins : Polynomial ℕ, ∃ c d N : ℕ, 0 < d ∧
    ∃ queries : List Bool × List Bool → List (List Bool),
    ∃ output : List Bool × List Bool × List ℕ → Bool,
      IsPolyTime queries ∧ IsPolyTime output ∧
      (∀ x : List Bool, N ≤ x.length → ∀ r : Fin (coins.eval x.length) → Bool,
        ∀ q ∈ queries (x, List.ofFn r), x.length ≤ q.length ^ d) ∧
      ∀ O ∈ oracles, ∀ x : List Bool,
        let m := coins.eval x.length
        let b := p.eval x.length + 2
        let success := {r : Fin m → Bool |
          let w := List.ofFn r
          output (x, w, (queries (x, w)).map fun q => min (O q) (q.length + c)) = L x}
        2 * b * success.ncard ≥ (b + 2) * 2 ^ m

def AdditiveOracles (β : ℕ → ℕ) : Set (List Bool → ℕ) :=
  {O | ∀ q, Nat.dist (O q) (K q) ≤ β q.length}

def Superlogarithmic (β : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, ∃ N : ℕ, ∀ n ≥ N, a * Nat.log 2 n < β n

-- One Boolean answer per string, with the density and exclusion tests at each
-- positive output length. There is no shorter seed length at n = 0.
def AvoidingOracles (ℓ : ℕ → ℕ) (H : ℕ → List Bool → List Bool) : Set (List Bool → ℕ) :=
  {O | (∀ q, O q ≤ 1) ∧ ∀ n : ℕ, 0 < n →
    (∀ s : List Bool, s.length = ℓ n → O (H n s) = 0) ∧
    2 * Set.ncard {w : Fin n → Bool | O (List.ofFn w) = 1} ≥ 2 ^ n}

/-- **Randomized non-adaptive reductions to approximating Kolmogorov complexity.**
A reduction draws a uniformly random string of polynomial length. Two polynomial-time
algorithms produce all queries from the input and coins alone, then decide from those
same data and the list of replies. Replies to $q$ are capped at $|q|+c$ for a fixed
natural $c$. For some positive integer $d$, every query satisfies $|q|^d \ge |x|$
on all sufficiently long inputs $x$. For every allowed oracle and every input of
length $n$, success has probability at least $1/2 + 1/(p(n)+2)$ for one polynomial
$p$ with natural coefficients, constant when constant advantage is required.

An additive oracle returns a natural number within $\beta(|q|)$ of the plain complexity
$K(q)$ on every string $q$, for a natural-valued tolerance $\beta$.

1. For $\beta=\omega(\log n)$, any computable language so reducible belongs to both
   $\mathsf{AM}$ and $\mathsf{coAM}$.
2. For each $\beta=O(\log n)$, every language in $\mathsf{NEXP}$ has such a reduction
   with constant advantage.
3. Such a reduction for CNF satisfiability with $\beta=\omega(\log n)$ implies that
   $\mathsf{PH}=\Sigma_k^p$ for some $k$.
4. The first conclusion also holds for reductions to avoiding a computable generator
   taking seeds of computable length $\ell(n)<n$ to $n$ bits for each $n>0$, where
   $n-\ell(n)=\omega(\log n)$. Every Boolean oracle rejecting its image and accepting
   at least half the strings at each positive length must work.

Source: ATLAS, *Randomized non-adaptive reductions to approximating Kolmogorov
complexity*, items 1–4 and *Hitting set generators and algorithms that avoid them*
(avoidance convention). The former credits [M. Saks and R. Santhanam, *On Randomized
Reductions to the Random Strings*, CCC 2022 (Theorem 3, Corollaries 4 and 5,
§1.1.1)][saksSanthanam2022randomStrings] (not read; unverified), and attributes the
second item to Hirahara. -/
theorem_wanted randomized_nonadaptive_reductions :
    (∀ L : DecisionProblem, Computable L → ∀ β, Superlogarithmic β →
      (∃ p, HonestReduction L (AdditiveOracles β) p) → L ∈ AM ∩ coAM) ∧
    (∀ L ∈ NEXP, ∀ β : ℕ → ℕ, (∃ a N : ℕ, ∀ n ≥ N, β n ≤ a * Nat.log 2 n) →
      ∃ b : ℕ, HonestReduction L (AdditiveOracles β) (Polynomial.C b)) ∧
    (∀ β, Superlogarithmic β → (∃ p, HonestReduction CookLevin.satDec (AdditiveOracles β) p) →
      ∃ k, PH = SigmaK k) ∧
    (∀ L : DecisionProblem, Computable L → ∀ (ℓ : ℕ → ℕ) (H : ℕ → List Bool → List Bool),
      Computable ℓ → Computable₂ H → (∀ n, 0 < n → ℓ n < n) →
      (∀ n, 0 < n → ∀ s : List Bool, s.length = ℓ n → (H n s).length = n) →
      Superlogarithmic (fun n => n - ℓ n) →
      (∃ p, HonestReduction L (AvoidingOracles ℓ H) p) → L ∈ AM ∩ coAM)

end Cslib.Kolmogorov
