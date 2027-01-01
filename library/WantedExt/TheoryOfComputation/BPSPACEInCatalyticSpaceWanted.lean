/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Borodin
public import CSLibExt.Computability.Complexity.BoundedErrorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized space runs in small catalytic space

The target statement that bounded-error randomized space $S$ runs in catalytic space with $O(S)$
work cells and $O(S^2)$ catalytic cells, with a tradeoff between the two.
-/

public section

namespace Cslib.Complexity.Catalytic

open Cslib.Complexity.Classes Cslib.BorodinWanted

/-- **Randomized space $S$ runs in catalytic space with $S$ work and $S^2$ catalytic cells.**
Let $S : \mathbb{N} \to \mathbb{N}$ be space constructible
(`Cslib.BorodinWanted.IsSpaceConstructible`) with $S(n) \ge \log_2 n$ for every $n$. Then
$\mathsf{BPSPACE}[S] \subseteq \mathsf{CSPACE}[S, S^2]$, and more generally, for every real
$\alpha$ with $1 \le \alpha \le 3/2$,
$\mathsf{BPSPACE}[S] \subseteq \mathsf{CSPACE}[S^{\alpha}, S^{3 - \alpha}]$. Here
$\mathsf{BPSPACE}$ is `Cslib.Complexity.Classes.BPSPACE` and $\mathsf{CSPACE}[\cdot, \cdot]$ is
`Cslib.Complexity.Catalytic.CSPACEBigO`, with work and catalytic space up to constant factors.

The real powers $S(n)^{\alpha}$ and $S(n)^{3 - \alpha}$ are rounded up to natural numbers.

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/pyne-bpspace-in-small-catalytic-space.md`,
which credits, with no full reference (no DOI or public link), Edward Pyne, *Derandomizing
Logspace with a Small Shared Hard Drive*, CCC (2024), LIPIcs 300, 4:1-4:20 (not read;
unverified).

The page also credits, with no full reference (no DOI or public link), Michal Koucký, Ian Mertz,
Edward Pyne and Sasha Sami, *Collapsing Catalytic Classes*, FOCS (2025), arXiv:2504.08444, ECCC
TR25-019 (not read; unverified). -/
public theorem_wanted bpspace_subset_cspaceBigO {S : ℕ → ℕ} (hS : IsSpaceConstructible S)
    (hlog : ∀ n : ℕ, Real.logb 2 n ≤ S n) :
    BPSPACE S ⊆ CSPACEBigO S (fun n ↦ S n ^ 2) ∧
      ∀ α : ℝ, 1 ≤ α → α ≤ 3 / 2 →
        BPSPACE S ⊆ CSPACEBigO (fun n ↦ ⌈(S n : ℝ) ^ α⌉₊) fun n ↦ ⌈(S n : ℝ) ^ (3 - α)⌉₊

end Cslib.Complexity.Catalytic
