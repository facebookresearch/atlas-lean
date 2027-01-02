/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.ComputableAnalysis.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Effective uniform convergence to a computable continuous limit

This module states, as a wanted theorem, Boche, Schaefer and Poor's theorem (Theorem 10 and the
second remark following its proof) (not read; unverified) that a monotone computable sequence of
computable continuous functions on $[0, 1]$ converging pointwise to a computable continuous
function converges uniformly with a computable rate.

## References

* [H. Boche, R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and
  non-approximability of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and
  §2.2, Theorem 10 and the second remark following its proof, pp. 9–10)][boche2020shannon]
  (not read; unverified)
-/

open Filter Topology

namespace InformationTheory

open Cslib.ComputableAnalysis

/-- **Effective uniform convergence to a computable continuous limit.** Let
$F : [0, 1] \to \mathbb R$ be computable continuous, and let $(F_N)_{N \ge 1}$ be a computable
sequence of computable continuous functions on $[0, 1]$ such that $F_N(x) \to F(x)$ for every
$x \in [0, 1]$. Boche, Schaefer and Poor (Theorem 10 and the second remark following its proof)
(not read; unverified) state that if for every $x \in [0, 1]$ the sequence $(F_N(x))_{N \ge 1}$
is nondecreasing, then there is a computable function $\varphi$ from positive integers to
positive integers such that $0 \le F(x) - F_N(x) < 2^{-M}$ for every positive integer $M$, every
$N \ge \varphi(M)$ and every $x \in [0, 1]$, and that if instead every such sequence is
nonincreasing, the same holds with $F_N(x) - F(x)$ in place of $F(x) - F_N(x)$.

Without a rate, the uniform convergence is Dini's theorem, which Mathlib proves as
`Monotone.tendstoUniformly_of_forall_tendsto` and `Antitone.tendstoUniformly_of_forall_tendsto`;
the content of this statement is that the rate $\varphi$ can be chosen computable.

Conventions: computable continuity, and computable sequences of computable continuous
functions, are `IsComputableContinuous` and `IsComputableContinuousSeq`; the sequence is indexed
by $\mathbb N$, and only its terms with $N \ge 1$ are constrained; $\varphi$ is a computable
function from $\mathbb N$ to $\mathbb N$ that is positive at every positive argument.

Source: as stated on the repository page
`graph/roadmap/InformationTheory/channel-coding/computability-of-channel-capacity/`
`effective-uniform-convergence-of-monotone-computable-functions.md`, which credits [H. Boche,
R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and non-approximability
of the finite state channel capacity* (§2.1, Definition 3, pp. 5–6, and §2.2, Theorem 10 and the
second remark following its proof, pp. 9–10)][boche2020shannon] (not read; unverified). -/
public theorem_wanted exists_computable_rate_of_monotone_tendsto (F : unitInterval → ℝ)
    (Fs : ℕ → unitInterval → ℝ) (hF : IsComputableContinuous F)
    (hFs : IsComputableContinuousSeq Fs) (hlim : ∀ x, Tendsto (fun N => Fs N x) atTop (𝓝 (F x))) :
    ((∀ x N, 1 ≤ N → Fs N x ≤ Fs (N + 1) x) →
      ∃ φ : ℕ → ℕ, Computable φ ∧ (∀ M, 0 < M → 0 < φ M) ∧
        ∀ M N, 0 < M → φ M ≤ N → ∀ x, 0 ≤ F x - Fs N x ∧ F x - Fs N x < (1 / 2 : ℝ) ^ M) ∧
    ((∀ x N, 1 ≤ N → Fs (N + 1) x ≤ Fs N x) →
      ∃ φ : ℕ → ℕ, Computable φ ∧ (∀ M, 0 < M → 0 < φ M) ∧
        ∀ M N, 0 < M → φ M ≤ N → ∀ x, 0 ≤ Fs N x - F x ∧ Fs N x - F x < (1 / 2 : ℝ) ^ M)

end InformationTheory
