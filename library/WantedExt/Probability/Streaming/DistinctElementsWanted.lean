/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Streaming.Algorithm
public import MathlibExt.Probability.Streaming.AMSSketch
public import Mathlib.Data.Nat.Log

/-!
# Constant-factor estimation of the number of distinct elements

`exists_streamingAlgorithm_failProb_le` states that for every `c > 2` there are a constant `K`
and, for every `n ≥ 2`, a one-pass randomized streaming algorithm over the alphabet `Fin n`
(`MathlibExt.Probability.Streaming.StreamingAlgorithm`) with `s` bits of memory and a seed of
`k` uniform random bits, where `s + k ≤ K ⌊log₂ n⌋`, whose output `Y` on every nonempty stream
satisfies `Y / F₀ ∈ [1 / c, c]` except on a fraction at most `2 / c` of the seeds
(`MathlibExt.Probability.Streaming.StreamingAlgorithm.failProb`). Here `F₀` is the number of
elements of positive frequency (`MathlibExt.Probability.Streaming.AMS.freq`).
-/

public section

namespace WantedExt.Probability.Streaming.DistinctElementsWanted

open MathlibExt.Probability.Streaming
open MathlibExt.Probability.Streaming.AMS (freq)

/-- **Existence of a logarithmic-space constant-factor estimator for distinct elements.**
Let $n \ge 2$ and consider streams $x_1, \dots, x_m$ of elements of
$\{1, \dots, n\}$. For a nonempty stream, the frequency $m_i$ of an element $i$ is its number
of occurrences, and $F_0 \ge 1$ is the number of distinct elements, the number of values $i$
with $m_i > 0$. A one-pass streaming algorithm with $s$ bits of memory and $k$ random bits reads
the stream once from left to right, keeping one of $2^s$ memory contents; its initial content,
its update on reading an element and its real output $Y$ depend on the current content and on a
seed of $k$ bits, drawn uniformly at random. The repository page states that for every $c > 2$
there are a constant $K$ and, for every $n \ge 2$, such an algorithm with
$s + k \le K \lfloor \log_2 n \rfloor$, so with $O(\log n)$ bits, whose output on every
nonempty stream satisfies $\Pr[Y/F_0 \notin [1/c, c]] \le 2/c$, the probability being over the
seed. Encoding the elements $1, \dots, n$ as $0, \dots, n - 1$, and counting the random bits
together with the memory bits in the space bound, are introduced here.

Source: as stated on the repository page
[Constant-factor estimation of the number of distinct elements](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/randomized-algorithms/sketching-streaming-and-similarity-hashing/streaming-and-memory-hierarchy-models/constant-factor-estimation-of-the-number-of.md),
which credits N. Alon, Y. Matias and M. Szegedy, *The space complexity of approximating the
frequency moments*, Journal of Computer and System Sciences 58(1):137–147, 1999,
Proposition 2.3 (not read; unverified). -/
public theorem_wanted exists_streamingAlgorithm_failProb_le :
    ∀ c : ℝ, 2 < c → ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∃ (s k : ℕ) (A : StreamingAlgorithm (Fin n) (Fin (2 ^ k)) s),
        s + k ≤ K * Nat.log 2 n ∧
          ∀ l : List (Fin n), l ≠ [] →
            A.failProb (fun l y =>
              y / ((Finset.univ.filter fun i => 0 < freq l i).card : ℝ) ∈ Set.Icc c⁻¹ c) l ≤
              2 / c

end WantedExt.Probability.Streaming.DistinctElementsWanted
