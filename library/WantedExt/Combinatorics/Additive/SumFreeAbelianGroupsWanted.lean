/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsLeMaxDistinctSumFreeCountSharp
import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph
public import MathlibExt.Combinatorics.Additive.LargeSumFreeSets
public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
public import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets
public import MathlibExt.GroupTheory.FiniteAbelian.SubgroupCount
public import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsLargestSumFreeCardUnivEq
public import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsTendstoProbLargestSumFreeCardRandom

/-!
# Sum-free sets in abelian groups

Statements from Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian
Groups*, INTEGERS 26 (2026), Article A97 (arXiv:2506.17401; definitions taken from the arXiv
TeX source): counts of maximal (distinct) sum-free sets, the container and structure lemmas
the paper quotes, and subgroup-counting lemmas. The quoted bounds on the number of maximal
independent sets in graphs are in `MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets`.

A *Schur triple* is `x + y = z`; it is *distinct* when `x, y, z` are pairwise distinct. The
paper's decompositions `G = ℤ_{2^{α₁}} ⊕ … ⊕ K` are written as explicit products.

Proved and moved to
`MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsLargestSumFreeCardUnivEq`:
`largestSumFreeCard_univ_eq`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

/-- **Trivial bound on sum-free subsets.** Let $G$ be a set with an addition. For every finite
subset $S \subseteq G$, the largest size of a sum-free subset of $S$ is at most $|S|$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, introduction. -/
public theorem largestSumFreeCard_le {G : Type*} [Add G] (S : Finset G) :
    largestSumFreeCard (S : Set G) ≤ S.card := by
  refine csSup_le' ?_
  rintro k ⟨T, hT, -, rfl⟩
  exact Finset.card_le_card (Finset.coe_subset.1 hT)

/-- **Number of maximal sum-free sets.** For a set $G$ with an addition, $f_{\max}(G)$ is the
number of maximal sum-free subsets of $G$, that is, of sets $S \subseteq G$ with $x + y \notin S$
for all $x, y \in S$ (including $x = y$) that are not properly contained in another such set;
it is $0$ if there are infinitely many.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, introduction. -/
public noncomputable def maxSumFreeCount (G : Type*) [Add G] : ℕ :=
  {S : Set G | Maximal IsSumFreeSet S}.ncard

/-- **Number of distinct Schur triples.** For a subset $F$ of a set $G$ with an addition, this is
the number of ordered pairs $(x, y)$ with $x, y \in F$ such that $x$, $y$ and $x + y$ are pairwise
distinct and $x + y \in F$, that is, the number of ordered distinct Schur triples $(x, y, x + y)$
in $F$. If there are infinitely many such pairs, the value is $0$ by convention.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, introduction and Lemma 1. -/
public noncomputable def distinctSchurTripleCount {G : Type*} [Add G] (F : Set G) : ℕ :=
  {xy : G × G | xy.1 ∈ F ∧ xy.2 ∈ F ∧ xy.1 ≠ xy.2 ∧ xy.1 + xy.2 ≠ xy.1 ∧
    xy.1 + xy.2 ≠ xy.2 ∧ xy.1 + xy.2 ∈ F}.ncard

/-- **Characterization of type I(p).** Let $G$ be a finite set and $p$ a natural number. Then $G$
is of type $\mathrm{I}(p)$ if and only if $p$ is prime, $p \equiv 2 \pmod 3$, $p$ divides $|G|$,
and $p \le q$ for every prime $q$ with $q \equiv 2 \pmod 3$ that divides $|G|$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Definition 1. -/
public theorem isTypeOneGroup_iff (G : Type*) [Fintype G] (p : ℕ) :
    IsTypeOneGroup G p ↔ p.Prime ∧ p % 3 = 2 ∧ p ∣ Fintype.card G ∧
      ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ Fintype.card G → p ≤ q :=
  Iff.rfl

/-- **Container lemma.** For every real $\delta > 0$ there is a natural number $n_0$ such that
every finite abelian group $G$ of order $n \ge n_0$ has a family $\mathcal{F}$ of subsets of $G$
with the following properties: (i) each $F \in \mathcal{F}$ contains at most $\delta n^2$ ordered
distinct Schur triples $(x, y, x + y)$; (ii) every distinct sum-free subset of $G$ is contained
in some $F \in \mathcal{F}$; (iii) $|\mathcal{F}| \le 2^{\delta n}$; (iv) every
$F \in \mathcal{F}$ is of the form $A \cup B$ with $A$ sum-free and $|B| \le \delta n$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Lemma 1 (`integers-2026-A97-lem-1`). -/
public theorem_wanted exists_distinct_sumFree_containers (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], n₀ ≤ Fintype.card G →
      ∃ 𝓕 : Set (Set G),
        (∀ F ∈ 𝓕, (distinctSchurTripleCount F : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ 2) ∧
        (∀ S : Set G, IsDistinctSumFreeSet S → ∃ F ∈ 𝓕, S ⊆ F) ∧
        (𝓕.ncard : ℝ) ≤ (2 : ℝ) ^ (δ * Fintype.card G) ∧
        ∀ F ∈ 𝓕, ∃ A B : Set G, F = A ∪ B ∧ IsSumFreeSet A ∧
          (B.ncard : ℝ) ≤ δ * Fintype.card G

/-- **Counting maximal sum-free sets in elementary abelian 2- and 3-groups.** Let $f_{\max}(G)$
be the number of maximal sum-free subsets of $G$. As $k \to \infty$, with $n = 2^k$,
$f_{\max}(\mathbb{Z}_2^k) = \bigl(\binom{n-1}{2} + o(1)\bigr) 2^{n/4}$, and with $n = 3^k$,
$f_{\max}(\mathbb{Z}_3^k) = \bigl((n-3)(n-1)/3 + o(1)\bigr) 3^{n/9}$; that is,
$f_{\max}(\mathbb{Z}_2^k)/2^{n/4} - \binom{n-1}{2} \to 0$ and
$f_{\max}(\mathbb{Z}_3^k)/3^{n/9} - (n-3)(n-1)/3 \to 0$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 3 (`integers-2026-A97-thm-3`). -/
public theorem_wanted maxSumFreeCount_elementary_two_three :
    Tendsto (fun k : ℕ => (maxSumFreeCount (Fin k → ZMod 2) : ℝ) /
        (2 : ℝ) ^ ((2 : ℝ) ^ k / 4) - ((2 ^ k - 1).choose 2 : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ => (maxSumFreeCount (Fin k → ZMod 3) : ℝ) /
        (3 : ℝ) ^ ((3 : ℝ) ^ k / 9) - ((3 : ℝ) ^ k - 3) * ((3 : ℝ) ^ k - 1) / 3)
        atTop (nhds 0)

end

end MetaMathlibExt
