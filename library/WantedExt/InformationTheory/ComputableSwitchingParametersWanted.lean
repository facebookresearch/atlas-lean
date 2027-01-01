/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.Rat.Denumerable

/-!
# Computable switching parameters from halting times

For a set $A$ of natural numbers that is recursively enumerable but not recursive, this module
states, as a wanted theorem, Boche, Schaefer and Poor's lemma (proof of Theorem 19)
(not read; unverified) that some computable sequence of reals in $[0, 1/2]$ is positive exactly
at the members of $A$.

## References

* [H. Boche, R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and
  non-approximability of the finite state channel capacity*][boche2020shannon] (§4.1, proof of
  Theorem 19, pp. 18–20, especially (14) and the construction of $\lambda_n^*$)
  (not read; unverified)
-/

namespace InformationTheory

/-- **Computable switching parameters from halting times.** Let $A \subseteq \mathbb N$ be
recursively enumerable but not recursive. Boche, Schaefer and Poor (proof of Theorem 19)
(not read; unverified) state that there is a sequence $(\lambda_n)_{n \in \mathbb N}$ of reals in
$[0, 1/2]$ with $\lambda_n > 0$ exactly when $n \in A$, and that this sequence is computable: a
single algorithm, given $n$ and a positive integer $k$, outputs a rational number within $2^{-k}$
of $\lambda_n$.

Conventions: recursively enumerable and recursive are Mathlib's `REPred` and `ComputablePred`.
The algorithm is a computable function $q : \mathbb N \to \mathbb N \to \mathbb Q$ (`Computable₂`,
with Mathlib's encoding of the rationals), and "within $2^{-k}$" means
$|\lambda_n - q(n, k)| \le 2^{-k}$ for every $n$ and every $k \ge 1$; the values $q(n, 0)$ are
unconstrained.

Source: as stated on the repository page
`graph/roadmap/InformationTheory/channel-coding/computability-of-channel-capacity/`
`computable-switching-parameters-from-halting-times.md`, which credits [H. Boche,
R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and non-approximability
of the finite state channel capacity*][boche2020shannon] (§4.1, proof of Theorem 19, pp. 18–20,
especially (14) and the construction of $\lambda_n^*$) (not read; unverified). -/
public theorem_wanted exists_computable_switching_parameters (A : Set ℕ)
    (hA : REPred fun n => n ∈ A) (hA' : ¬ComputablePred fun n => n ∈ A) :
    ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧ (∀ n, 0 < lam n ↔ n ∈ A) ∧
      ∃ q : ℕ → ℕ → ℚ, Computable₂ q ∧
        ∀ n k, 0 < k → |lam n - (q n k : ℝ)| ≤ (1 / 2 : ℝ) ^ k

end InformationTheory
