/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper bounds on the reticulation number of three or more trees

Wu and Zhang bound the reticulation number $R(\mathcal T)$, the least reticulation number of a
phylogenetic network displaying every tree of a set $\mathcal T$ of $m$ rooted binary phylogenetic
trees on $n$ taxa, below the bound $(m - 1)(n - 2)$ that holds for every nonempty set of trees when
$n \ge 2$. For three trees, $R \le 2n - 2 - \Theta(\log \log n)$, $R \le 2n - n^{1/3} - 2$ when the
three trees are caterpillars, and $R \le 2n - 5$ for $n \ge 5$; for many trees, the saving over
$(m - 1)(n - 2)$ is of order $m \sqrt m$, or $n^3$ when $m > n(n - 1) + 1/6$. The facts on two trees
stated with them are: $R(T, T')$ is the size of a maximum acyclic agreement forest minus one, at
most $n - 2$, with equality for two conjugate caterpillars; a rooted agreement subtree on $k$ taxa
gives $R(T, T') \le n - k$; a tree that is not a caterpillar gives $R(T, T') \le n - 3$ for
$n \ge 5$; and a pair of trees with $R(T_1, T_2) = d$ in a set of $m$ trees gives
$R(\mathcal T) \le (m - 2)(n - 2) + d$.

The networks, the display of a tree, $R(\mathcal T)$, caterpillars, rooted agreement subtrees and
acyclic agreement forests are those of
`Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees`, with the bounds stated for at least
two taxa. The source writes the savings with $\Theta$; for an upper bound on $R$ only a lower
bound on the saving matters, so the statements here give it as a constant multiple of the order
the source names, from some point on.

## References

* Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple trees in
  a phylogenetic network*, arXiv:2408.14202v1 (2024): Theorem 2.1, Lemma 2.2 and Proposition 2.3
  (Section 2), Propositions 3.1 and 3.2 (Section 3), Propositions 4.2, 4.4 and 4.5 and Theorem 4.3
  (Section 4), and Theorem 5.1 with its derivation in Section 5.2.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ReticulationNumberMultipleTreesWanted

universe u

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees

/-- **Reticulation number of two trees, and of a set of trees containing a given pair** (Wu and
Zhang, Theorem 2.1 and Propositions 2.3, 3.1 and 3.2). Let $X$ be a set of $n \ge 2$ taxa. For a
set $\mathcal T$ of rooted binary phylogenetic trees on $X$, let $R(\mathcal T)$ be the least
reticulation number of a phylogenetic network on $X$ displaying every tree of $\mathcal T$, and
write $R(T, T')$ for $R(\{T, T'\})$. Then:

1. for all trees $T, T'$ on $X$, some phylogenetic network on $X$ displays both, and $R(T, T')$ is
   the size of a maximum acyclic agreement forest of $T$ and $T'$, each with an added outgroup
   $\rho$, minus one: the least number of parts of a partition of $X \cup \{\rho\}$ that is an
   acyclic agreement forest, minus one;
2. $R(T, T') \le n - 2$ for all trees $T, T'$ on $X$;
3. for two conjugate caterpillars, $R(T, T') = n - 2$: if $\ell_1, \dots, \ell_n$ numbers the taxa
   of $X$, $T$ is the caterpillar $C(\ell_1 \ell_2 \cdots \ell_{n-2} \{\ell_{n-1} \ell_n\})$ and
   $T'$ the caterpillar $C(\ell_n \ell_{n-1} \cdots \ell_3 \{\ell_2 \ell_1\})$ of the reversed
   numbering;
4. if $T$ and $T'$ have a rooted agreement subtree with taxon set $Y \subseteq X$, of $k$ taxa,
   then $R(T, T') \le n - k$;
5. if $n \ge 5$ and $T$ is not a caterpillar, then $R(T, T') \le n - 3$;
6. for every nonempty finite set $\mathcal T$ of $m$ trees on $X$, some phylogenetic network on
   $X$ displays every tree of $\mathcal T$ and has reticulation number at most $(m - 1)(n - 2)$;
7. for every finite set $\mathcal T$ of $m$ trees on $X$ and two distinct trees
   $T_1, T_2 \in \mathcal T$ with $R(T_1, T_2) = d$, $R(\mathcal T) \le (m - 2)(n - 2) + d$.

The caterpillar $C(\ell_1 \ell_2 \cdots \ell_{n-2} \{\ell_{n-1} \ell_n\})$ has a root with the
leaf $\ell_1$ as a child; its other child has the leaf $\ell_2$, and so on, down to the deepest
internal vertex, whose children are the leaves $\ell_{n-1}$ and $\ell_n$.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024): Theorem 2.1 (items 1 to 3), which the
source cites from earlier work, with the outgroup convention of Section 2.1; Proposition 3.1 (item
4) and Proposition 3.2 (item 5), proved there; and the bound $(m - 1)(n - 2)$ of Section 2.3 (item
6) and Proposition 2.3 (item 7), both cited there from earlier work. The page states these for every
number $n$ of taxa; the condition $n \ge 2$ is added here. -/
theorem_wanted reticulationNumber_two_trees {α : Type*} [DecidableEq α] {X : Finset α}
    (hX : 2 ≤ X.card) :
    (∀ T T' : RootedBinaryTree X,
      (∃ N : Network X, N.IsNetwork ∧ N.Displays T ∧ N.Displays T') ∧
        reticulationNumber X {T, T'} = maafSize T T' - 1) ∧
    (∀ T T' : RootedBinaryTree X, reticulationNumber X {T, T'} ≤ X.card - 2) ∧
    (∀ (k : ℕ) (ℓ : Fin (k + 2) → α), Function.Injective ℓ → (∀ i, ℓ i ∈ X) →
      X.card = k + 2 → ∀ T T' : RootedBinaryTree X,
        (∃ t : PlaneTree.On X, t.1 = caterpillar k ℓ ∧ ⟦t⟧ = T) →
        (∃ t' : PlaneTree.On X, t'.1 = caterpillar k (ℓ ∘ Fin.rev) ∧ ⟦t'⟧ = T') →
          reticulationNumber X {T, T'} = k) ∧
    (∀ (T T' : RootedBinaryTree X) (Y : Finset α), AgreeOn T T' Y →
      reticulationNumber X {T, T'} ≤ X.card - Y.card) ∧
    (5 ≤ X.card → ∀ T T' : RootedBinaryTree X, ¬ IsCaterpillar T →
      reticulationNumber X {T, T'} ≤ X.card - 3) ∧
    (∀ 𝒯 : Finset (RootedBinaryTree X), 𝒯.Nonempty →
      ∃ N : Network X, N.IsNetwork ∧ (∀ T ∈ 𝒯, N.Displays T) ∧
        N.reticulations ≤ (𝒯.card - 1) * (X.card - 2)) ∧
    ∀ 𝒯 : Finset (RootedBinaryTree X), ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ →
      reticulationNumber X ↑𝒯 ≤ (𝒯.card - 2) * (X.card - 2) + reticulationNumber X {T₁, T₂}

/-- **Upper bounds on the reticulation number of three trees** (Wu and Zhang, Propositions 4.2,
4.4 and 4.5 and Theorem 4.3). For a finite set $X$ of $n$ taxa and rooted binary phylogenetic trees
$T_1, T_2, T_3$ on $X$, let $R(T_1, T_2, T_3)$ be the least reticulation number of a phylogenetic
network on $X$ displaying the three trees. Then:

1. there are a constant $c > 0$ and an $n_0$ such that, whenever $n \ge n_0$, some two of
   $T_1, T_2, T_3$ have a rooted agreement subtree with at least $c \log \log n$ taxa, and
   $R(T_1, T_2, T_3) \le 2n - 2 - c \log \log n$;
2. if $n \ge 2$ and the three trees are caterpillars, $R(T_1, T_2, T_3) \le 2n - n^{1/3} - 2$;
3. if $n \ge 5$, $R(T_1, T_2, T_3) \le 2n - 5$.

Here $\log$ is the natural logarithm, and the constants $c$ and $n_0$ do not depend on $X$ or on
the trees.

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Section 4: Proposition 4.2 and
Theorem 4.3 (item 1), which state the agreement subtree size as $\Theta(\log \log n)$ and the bound
as $2n - 2 - \Theta(\log \log n)$, using Lemma 2.2, which the source cites from earlier work;
Proposition 4.4 (item 2), whose proof uses a lemma on common subsequences of three permutations
cited from earlier work; and Proposition 4.5 (item 3). The page states item 2 for every number $n$
of taxa; the condition $n \ge 2$ is added here. -/
theorem_wanted reticulationNumber_three_trees :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (α : Type u) [DecidableEq α] (X : Finset α), n₀ ≤ X.card →
      ∀ T₁ T₂ T₃ : RootedBinaryTree X,
        (∃ Y : Finset α, (AgreeOn T₁ T₂ Y ∨ AgreeOn T₁ T₃ Y ∨ AgreeOn T₂ T₃ Y) ∧
          c * Real.log (Real.log X.card) ≤ Y.card) ∧
        (reticulationNumber X {T₁, T₂, T₃} : ℝ) ≤
          2 * X.card - 2 - c * Real.log (Real.log X.card)) ∧
    (∀ (α : Type u) [DecidableEq α] (X : Finset α), 2 ≤ X.card →
      ∀ T₁ T₂ T₃ : RootedBinaryTree X, IsCaterpillar T₁ → IsCaterpillar T₂ → IsCaterpillar T₃ →
        (reticulationNumber X {T₁, T₂, T₃} : ℝ) ≤
          2 * X.card - (X.card : ℝ) ^ ((1 : ℝ) / 3) - 2) ∧
    ∀ (α : Type u) [DecidableEq α] (X : Finset α), 5 ≤ X.card →
      ∀ T₁ T₂ T₃ : RootedBinaryTree X, reticulationNumber X {T₁, T₂, T₃} ≤ 2 * X.card - 5

/-- **Upper bound on the reticulation number of many trees** (Wu and Zhang, Theorem 5.1). There
are a constant $c > 0$ and an $m_0$ such that, for every finite set $X$ of $n$ taxa and every set
$\mathcal T$ of $m \ge m_0$ rooted binary phylogenetic trees on $X$, the least reticulation number
$R(\mathcal T)$ of a phylogenetic network on $X$ displaying every tree of $\mathcal T$ satisfies

$$R(\mathcal T) \le (m - 1)(n - 2) - c \, m^{3/2} \quad \text{if } m \le n(n - 1) + 1/6,
\qquad R(\mathcal T) \le (m - 1)(n - 2) - c \, n^3 \quad \text{otherwise.}$$

Source: Y. Wu and L. Zhang, *Bounding the number of reticulation events for displaying multiple
trees in a phylogenetic network*, arXiv:2408.14202v1 (2024), Theorem 5.1, which states the bounds
$(m - 1)(n - 2) - \Theta(m \sqrt m)$ and $(m - 1)(n - 2) - \Theta(n^3)$ for the two ranges of
$m$, with the derivation of Section 5.2. -/
theorem_wanted reticulationNumber_many_trees :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ (α : Type u) [DecidableEq α] (X : Finset α)
      (𝒯 : Finset (RootedBinaryTree X)), m₀ ≤ 𝒯.card →
        (reticulationNumber X ↑𝒯 : ℝ) ≤ ((𝒯.card : ℝ) - 1) * ((X.card : ℝ) - 2) -
          if (𝒯.card : ℝ) ≤ X.card * ((X.card : ℝ) - 1) + 1 / 6 then
            c * (𝒯.card : ℝ) ^ ((3 : ℝ) / 2)
          else c * (X.card : ℝ) ^ 3

end WantedExt.Biology.Phylogenetics.ReticulationNumberMultipleTreesWanted
