/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Erdős sumset conjecture (Erdős Problem 109)

Erdős Problem 109: any `A ⊆ ℕ` of positive upper density contains a sumset `B + C` where both `B`
and `C` are infinite.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import MathlibExt.Data.Set.Density

@[expose] public section

namespace MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted

/-!
Source: Erdős Problem 109 in the community Erdős problem database, teorth/erdosproblems,
`data/problems.yaml` lines 1978–1995 at commit 3c68f89625581208d3f2b47d754403d5893ee74b,
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L1978-L1995.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-109`), CC BY 4.0.

Upper density is `MathlibExt`'s `Set.upperDensity`, `limsup_{N → ∞} |A ∩ [0, N)| / N`. Compared with
the formal-conjectures statement `ErdosProblems/109.lean` (equivalent; no code imported).
-/

open Pointwise

/-- **Erdős Problem 109 (the Erdős sumset conjecture).** The upper density of a set
$A \subseteq \mathbb{N}$ is $\limsup_{N \to \infty} \lvert A \cap \{0, \dots, N - 1\} \rvert / N$.
This is the statement that every set $A \subseteq \mathbb{N}$ of positive upper density contains
$B + C = \{b + c \mid b \in B, c \in C\}$ for some infinite sets $B, C \subseteq \mathbb{N}$. -/
def sumsetInPositiveUpperDensity : Prop :=
  ∀ A : Set ℕ, 0 < A.upperDensity → ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A

/-- **Moreira–Richter–Robertson theorem (the Erdős sumset conjecture).** The statement that every
set $A \subseteq \mathbb{N}$ of positive upper density contains
$B + C = \{b + c \mid b \in B, c \in C\}$ for some infinite sets $B, C \subseteq \mathbb{N}$,
where the upper density of $A$ is
$\limsup_{N \to \infty} \lvert A \cap \{0, \dots, N - 1\} \rvert / N$.

Source: J. Moreira, F. K. Richter and D. Robertson, "A proof of a sumset conjecture of Erdős",
Ann. of Math. (2) 189(2) (2019), 605–652, https://doi.org/10.4007/annals.2019.189.2.4, Theorem 1.2
(numbering of arXiv:1803.00498v6), which in their words "verifies a generalization of Conjecture
1.1 to Følner sequences", their statement of the Erdős sumset conjecture. The problem is Erdős
Problem 109 in the community Erdős problem database, which lists it as the Erdős sumset conjecture
with status proved (teorth/erdosproblems, `data/problems.yaml` lines 1978–1995 at commit
3c68f89625581208d3f2b47d754403d5893ee74b,
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L1978-L1995).
-/
public theorem_wanted sumsetInPositiveUpperDensity_holds : sumsetInPositiveUpperDensity

end MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted
