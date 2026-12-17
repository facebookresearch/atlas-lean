/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CherryDistribution

@[expose] public section

/-!
# Cherries and pitchforks of unrooted PDA trees

Choi, Thompson and Wu study the number `Bₙ` of cherries — pairs of taxa whose
leaves share a neighbour — and the number `Aₙ` of pitchforks — subtrees with
exactly three leaves — of a random unrooted binary phylogenetic tree with `n`
taxa, under the PDA model, where the tree is uniform over the `(2n - 5)‼`
isomorphism classes, and under the YHK model, where it grows by attaching
each new leaf to a uniformly chosen pendant edge.

The repository already carries the trees and the PDA cherry law:
`UnrootedBinaryTree`, `TreeClass n`, `cherryCount`, `uniformProb` and
`cherryMean` in `Domains.Biology.ComputationalBiology.CherryDistribution`,
with the closed form `uniformProb_cherryCount_eq`, the mean `cherryMean_eq`
and the variance `cherryVariance_eq` already stated or proved there. This file
adds what the page states beyond them: the recursion in `n` for the PDA
cherry law, the pitchfork count with its PDA mean, the strict log-concavity of
the PDA cherry law and its mode `⌈n/4⌉`.

The YHK half of the page — the recursion, the mean, the variance, the
pitchfork mean, and the log-concavity and likelihood-ratio statements against
the PDA law — is not in this file. Stating it honestly needs the YHK law
itself on `TreeClass n`, which needs an operation attaching a new leaf to a
pendant edge of an `UnrootedBinaryTree` together with the proofs that the
result is again one; that construction does not exist in the repository yet.
The pull request says so and names it as the next piece of work.

Sources: Kwok Pui Choi, Ariadne Thompson and Taoyang Wu, "On cherry and
pitchfork distributions of random rooted and unrooted phylogenetic trees",
Theoretical Population Biology 132 (2020), 1-15,
https://doi.org/10.1016/j.tpb.2020.02.001; read in arXiv:2002.12643v1, whose
numbering is used here, https://doi.org/10.48550/arXiv.2002.12643.
-/

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

/-- The number of **pitchforks** of `T`: the three-element sets of taxa whose
leaves are the leaves of a subtree joined to the rest of the tree by a single
edge, that is, a cherry together with a third leaf on the neighbouring
vertex. For `n ≥ 5` taxa these are the subtrees with exactly three leaves. -/
noncomputable def pitchforkCount {X : Type} (T : UnrootedBinaryTree X) : ℕ :=
  Nat.card {s : Finset X // s.card = 3 ∧ ∃ u v : T.V, T.G.Adj u v ∧
    ∃ x ∈ s, (∀ y ∈ s, y ≠ x → T.G.Adj (T.label y : T.V) u) ∧
      T.G.Adj (T.label x : T.V) v}

/-- The isomorphism classes whose pitchfork count satisfies `P`. -/
def pitchforkClassesWith (n : ℕ) (P : ℕ → Prop) : Set (TreeClass n) :=
  {q | ∃ T : UnrootedBinaryTree (Fin n), Quot.mk _ T = q ∧ P (pitchforkCount T)}

/-- The probability, under the uniform (PDA) model on `n` taxa, that the
pitchfork count satisfies `P`. -/
noncomputable def uniformPitchforkProb (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (Nat.card (pitchforkClassesWith n P) : ℝ) / Nat.card (TreeClass n)

/-- The mean number of pitchforks under the uniform model on `n` taxa. -/
noncomputable def pitchforkMean (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n.choose 3 + 1), (k : ℝ) * uniformPitchforkProb n (· = k)

/-- **The PDA cherry recursion** (Choi, Thompson and Wu, Theorem 3, Eq. (23)).
For `n ≥ 4` and `1 < k < n` the uniform cherry probabilities satisfy
`P(B_{n+1} = k) = (n + 2k - 3)/(2n - 3) P(Bₙ = k) + (n - 2k + 2)/(2n - 3) P(Bₙ = k - 1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 3, Eq. (23). -/
theorem_wanted uniformProb_cherryCount_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 1 < k)
    (hkn : k < n) :
    uniformProb (n + 1) (· = k) =
      ((n : ℝ) + 2 * k - 3) / (2 * n - 3) * uniformProb n (· = k) +
        ((n : ℝ) - 2 * k + 2) / (2 * n - 3) * uniformProb n (· = k - 1)

/-- **The PDA pitchfork mean** (Choi, Thompson and Wu, Proposition 2). For
`n ≥ 6` the mean number of pitchforks of a uniform unrooted binary tree is
`n(n-1)(n-2) / (2 (2n-5) (2n-7))`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Proposition 2. -/
theorem_wanted pitchforkMean_eq (n : ℕ) (hn : 6 ≤ n) :
    pitchforkMean n =
      (n : ℝ) * (n - 1) * (n - 2) / (2 * (2 * n - 5) * (2 * n - 7))

/-- **Strict log-concavity of the PDA cherry law** (Choi, Thompson and Wu,
Theorem 7, Eq. (54)). For `n ≥ 4` and `2 ≤ k ≤ n / 2` the uniform cherry
probability mass function satisfies `P(Bₙ = k)² > P(Bₙ = k-1) P(Bₙ = k+1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7, Eq. (54). -/
theorem_wanted uniformProb_cherryCount_strictLogConcave (n k : ℕ) (hn : 4 ≤ n)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    uniformProb n (· = k - 1) * uniformProb n (· = k + 1) <
      uniformProb n (· = k) ^ 2

/-- **The mode of the PDA cherry law** (Choi, Thompson and Wu, Theorem 7).
For `n > 8` the uniform cherry probabilities increase up to `⌈n/4⌉` and
decrease after it, so `⌈n/4⌉` is the unique mode.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7. -/
theorem_wanted uniformProb_cherryCount_mode (n : ℕ) (hn : 8 < n) :
    (∀ k, 2 ≤ k → k ≤ (n + 3) / 4 →
        uniformProb n (· = k - 1) < uniformProb n (· = k)) ∧
      ∀ k, (n + 3) / 4 ≤ k → 2 * k ≤ n →
        uniformProb n (· = k + 1) < uniformProb n (· = k)

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
