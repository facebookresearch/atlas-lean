/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.AgreementSubtrees
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Perm

/-!
# The expected maximum agreement subtree of a tree and a random relabelling

For a rooted binary tree `T` with leaves labelled by `{0, …, n - 1}` and a uniformly random
permutation `σ` of the labels, write `E` for the expected size of a maximum agreement subtree of
`T` and of its relabelling `σ • T`. This module states, after Misra and Sullivant:

* the lower bound with the ceiling of the square root: `E ≥ (1 - e⁻¹) n / (4 ⌈√n⌉)` and
  `(1 - e⁻¹) n / (4 ⌈√n⌉) ≥ (1 - e⁻¹) √n / 8` for every `n ≥ 2`
  (`expect_mast_smul_lower_bound_ceil`; Theorem 2.6 with inequalities proved in
  `MathlibExt.Combinatorics.Enumerative.AgreementSubtrees`);
* the stronger lower bound printed in the source for every number of leaves,
  `E ≥ (1 - e⁻¹) √n / 4` for every `n ≥ 2` (`expect_mast_smul_lower_bound`; Theorem 2.6), and its
  case of a perfect square `n` (`expect_mast_smul_lower_bound_of_isSquare`);
* the upper bound: for any `c > e √2`, `E ≤ c √n` for all large `n` (Corollary 3.8), as for the
  expectation for two independent trees from any exchangeable distribution (Theorem 3.7);
* the order `E = Θ(√n)` whatever the shape of `T` (Theorem 3.9);
* the equality of `E` with the expectation for two independent uniform trees of the shape of `T`
  (§1, p. 2);
* blobifications: every tree with `n` leaves has a `k`-blobification with at least `n / (4k)`
  blobs for `2 ≤ k ≤ n` (Proposition 2.4).

## References

* [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for
  a given tree shape*][misra2018mast]
-/

public section

namespace WantedExt.Biology.ExpectedAgreementSubtreeWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators ENNReal

/-- **Expected agreement with a random relabelling: lower bound.** Let $n \ge 2$ and consider a
rooted binary tree $T$ with $n$ leaves labelled bijectively by $\{0, \dots, n - 1\}$. For a
permutation $\sigma$ of the labels, let $\sigma \cdot T$ be $T$ with each leaf label $a$ replaced
by $\sigma(a)$, and let $\mathrm{mast}(T, \sigma \cdot T)$ be the largest size of a set $Y$ of
labels on which the restrictions of $T$ and $\sigma \cdot T$ are isomorphic as leaf-labelled
trees, where a restriction keeps the leaves labelled in $Y$ and the vertices above them, then
suppresses every vertex left with a single child. Then the average $E$ of
$\mathrm{mast}(T, \sigma \cdot T)$ over all $n!$ permutations $\sigma$, that is, its expectation
for a uniformly random relabelling, satisfies

$$E \ge \frac{\sqrt n \, \bigl(1 - e^{-1}\bigr)}{4}.$$

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Theorem 2.6, p. 4)][misra2018mast], stated there for every number of
leaves $n$. The source does not prove the case where $n$ is not a perfect square: its proof of
Theorem 2.6 takes the $\sqrt n$-blobification of the trees, and Definition 2.1 (p. 3) defines
$k$-blobifications for an integer $k$. -/
public theorem_wanted expect_mast_smul_lower_bound (n : ℕ) (hn : 2 ≤ n)
    (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) :
    Real.sqrt n * (1 - Real.exp (-1)) / 4 ≤ 𝔼 σ : Equiv.Perm (Fin n), (T.mast (σ • T) : ℝ)

/-- **Expected agreement with a random relabelling: ceiling form of the lower bound.** Let
$n \ge 2$, let $k = \lceil \sqrt n \rceil$ and consider a rooted binary tree $T$ with $n$
leaves labelled bijectively by $\{0, \dots, n - 1\}$. For a permutation $\sigma$ of the
labels, let $\sigma \cdot T$ be $T$ with each leaf label $a$ replaced by $\sigma(a)$, and let
$\mathrm{mast}(T, \sigma \cdot T)$ be the largest size of a set $Y$ of labels on which the
restrictions of $T$ and $\sigma \cdot T$ are isomorphic as leaf-labelled trees, where a
restriction keeps the leaves labelled in $Y$ and the vertices above them, then suppresses every
vertex left with a single child. Then the average $E$ of $\mathrm{mast}(T, \sigma \cdot T)$
over all $n!$ permutations $\sigma$ satisfies

$$E \ge \frac{(1 - e^{-1})\, n}{4k} \ge \frac{(1 - e^{-1}) \sqrt n}{8}.$$

Source: the ATLAS roadmap page *Expected maximum agreement subtree of a tree and a random
relabelling is order square root*, and [P. Misra and S. Sullivant, *Bounds on the expected size of
the maximum agreement subtree for a given tree shape* (Theorem 2.6, p. 4)][misra2018mast], stated
there for every number of leaves $n$ with the bound $\sqrt n \, (1 - e^{-1}) / 4$, together with
the inequalities $(1 - e^{-1}) \sqrt n / 8 \le (1 - e^{-1})\, n / (4k)$ and
$(1 - e^{-1})\, n / (4k) \le (1 - e^{-1}) \sqrt n / 4$, which are derived here. The source does
not prove the case where $n$ is not a perfect square: its proof of Theorem 2.6 takes the
$\sqrt n$-blobification of the trees, and Definition 2.1 (p. 3) defines $k$-blobifications for an
integer $k$. -/
public theorem_wanted expect_mast_smul_lower_bound_ceil (n : ℕ) (hn : 2 ≤ n)
    (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) :
    (1 - Real.exp (-1)) * n / (4 * ⌈Real.sqrt n⌉₊) ≤
        𝔼 σ : Equiv.Perm (Fin n), (T.mast (σ • T) : ℝ) ∧
      (1 - Real.exp (-1)) * Real.sqrt n / 8 ≤ (1 - Real.exp (-1)) * n / (4 * ⌈Real.sqrt n⌉₊)

/-- **Expected agreement with a random relabelling: lower bound for a perfect square.** Let
$n \ge 2$ be a perfect square and consider a rooted binary tree $T$ with $n$ leaves labelled
bijectively by $\{0, \dots, n - 1\}$. For a permutation $\sigma$ of the labels, let
$\sigma \cdot T$ be $T$ with each leaf label $a$ replaced by $\sigma(a)$, and let
$\mathrm{mast}(T, \sigma \cdot T)$ be the largest size of a set $Y$ of labels on which the
restrictions of $T$ and $\sigma \cdot T$ are isomorphic as leaf-labelled trees, where a
restriction keeps the leaves labelled in $Y$ and the vertices above them, then suppresses every
vertex left with a single child. Then the average $E$ of $\mathrm{mast}(T, \sigma \cdot T)$
over all $n!$ permutations $\sigma$ satisfies

$$E \ge \frac{\sqrt n \, \bigl(1 - e^{-1}\bigr)}{4}.$$

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Theorem 2.6, p. 4, with Definition 2.1, Proposition 2.4 and
Lemma 2.5)][misra2018mast]. -/
public theorem_wanted expect_mast_smul_lower_bound_of_isSquare (n : ℕ) (hn : 2 ≤ n)
    (hsq : IsSquare n) (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) :
    Real.sqrt n * (1 - Real.exp (-1)) / 4 ≤ 𝔼 σ : Equiv.Perm (Fin n), (T.mast (σ • T) : ℝ)

/-- **Expected agreement with a random relabelling: upper bound.** For every real number
$c > e \sqrt 2$ there is a natural number $m$ such that, for every $n \ge m$ and every rooted
binary tree $T$ with $n$ leaves labelled bijectively by $\{0, \dots, n - 1\}$, the average $E$ of
$\mathrm{mast}(T, \sigma \cdot T)$ over all $n!$ permutations $\sigma$ of the labels satisfies
$E \le c \sqrt n$. Here $\sigma \cdot T$ is $T$ with each leaf label $a$ replaced by $\sigma(a)$,
and $\mathrm{mast}(T, \sigma \cdot T)$ is the largest size of a set $Y$ of labels on which the
restrictions of $T$ and $\sigma \cdot T$ are isomorphic as leaf-labelled trees, where a
restriction keeps the leaves labelled in $Y$ and the vertices above them, then suppresses every
vertex left with a single child. The number $m$ depends only on $c$, not on the shape of $T$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Corollary 3.8 and Theorem 3.7)][misra2018mast]. -/
public theorem_wanted expect_mast_smul_upper_bound (c : ℝ) (hc : Real.exp 1 * Real.sqrt 2 < c) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ T : RootedBinaryTree (Finset.univ : Finset (Fin n)),
      𝔼 σ : Equiv.Perm (Fin n), (T.mast (σ • T) : ℝ) ≤ c * Real.sqrt n

/-- **Expected agreement with a random relabelling: square-root order.** For each natural number
$m$ let $T_m$ be a rooted binary tree with $n = m + 2$ leaves labelled bijectively by
$\{0, \dots, n - 1\}$, and let $E_m$ be the average of $\mathrm{mast}(T_m, \sigma \cdot T_m)$
over all permutations $\sigma$ of the labels. Here $\sigma \cdot T_m$ is $T_m$ with each leaf
label $a$ replaced by $\sigma(a)$, and $\mathrm{mast}$ is the largest size of a set $Y$ of labels
on which the restrictions of the two trees are isomorphic as leaf-labelled trees, where a
restriction keeps the leaves labelled in $Y$ and the vertices above them, then suppresses every
vertex left with a single child. Then $E_m = \Theta(\sqrt{m + 2})$ as $m \to \infty$, that is,
$E_m = O(\sqrt{m + 2})$ and $\sqrt{m + 2} = O(E_m)$, whatever the shapes of the trees $T_m$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Theorem 3.9, p. 7)][misra2018mast], stated there for every number of
leaves. The source does not prove the lower half for numbers of leaves that are not perfect
squares: Theorem 3.9 combines Corollary 3.8 with Theorem 2.6, whose proof takes the
$\sqrt n$-blobification of the trees, and Definition 2.1 (p. 3) defines $k$-blobifications for an
integer $k$. -/
public theorem_wanted expect_mast_smul_isTheta
    (T : (m : ℕ) → RootedBinaryTree (Finset.univ : Finset (Fin (m + 2)))) :
    Asymptotics.IsTheta Filter.atTop
      (fun m : ℕ => 𝔼 σ : Equiv.Perm (Fin (m + 2)), ((T m).mast (σ • T m) : ℝ))
      (fun m : ℕ => Real.sqrt ((m : ℝ) + 2))

/-- **A tree and its random relabelling as a uniform pair of the same shape.** Consider a rooted
binary tree $T$ with $n$ leaves labelled bijectively by $\{0, \dots, n - 1\}$, and the finite set
$S$ of all rooted binary trees whose leaves are labelled bijectively by $\{0, \dots, n - 1\}$ and
that have the shape of $T$ (the same unlabelled rooted tree, up to exchanging children). Then the
average of $\mathrm{mast}(T, \sigma \cdot T)$ over all permutations $\sigma$ of the labels equals
the average of $\mathrm{mast}(T_1, T_2)$ over all pairs $(T_1, T_2) \in S \times S$. Here
$\sigma \cdot T$ is $T$ with each leaf label $a$ replaced by $\sigma(a)$, and
$\mathrm{mast}(T_1, T_2)$ is the largest size of a set $Y$ of labels on which the restrictions of
$T_1$ and $T_2$ are isomorphic as leaf-labelled trees, where a restriction keeps the leaves
labelled in $Y$ and the vertices above them, then suppresses every vertex left with a single
child. Equivalently, the expected size of a maximum agreement subtree is the same when $T_2$ is a
uniformly random relabelling of $T_1 = T$ as when $T_1$ and $T_2$ are independent and uniform on
$S$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1, p. 2, and the statements of Theorem 2.6, Corollary 3.8 and
Theorem 3.9)][misra2018mast], which describe the random pair in both ways. -/
public theorem_wanted expect_mast_smul_eq_expect_mast_sameShape (n : ℕ)
    (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) :
    let S := (Set.toFinite
      {T' : RootedBinaryTree (Finset.univ : Finset (Fin n)) | T'.shape = T.shape}).toFinset
    𝔼 σ : Equiv.Perm (Fin n), (T.mast (σ • T) : ℝ) = 𝔼 T₁ ∈ S, 𝔼 T₂ ∈ S, (T₁.mast T₂ : ℝ)

/-- **Expected agreement under an exchangeable distribution: upper bound.** For every real number
$c > e \sqrt 2$ there is a natural number $m$ such that the following holds for every $n \ge m$.
Let $P$ be an exchangeable probability distribution on the set of rooted binary trees whose
leaves are labelled bijectively by $\{0, \dots, n - 1\}$, that is, $P(\sigma \cdot T) = P(T)$ for
every tree $T$ and every permutation $\sigma$ of the labels, where $\sigma \cdot T$ is $T$ with
each leaf label $a$ replaced by $\sigma(a)$. If $T_1$ and $T_2$ are drawn independently from
$P$, the expected size

$$\sum_{T_1, T_2} P(T_1) \, P(T_2) \, \mathrm{mast}(T_1, T_2)$$

of a maximum agreement subtree is at most $c \sqrt n$, where $\mathrm{mast}(T_1, T_2)$ is the
largest size of a set $Y$ of labels on which the restrictions of $T_1$ and $T_2$ are isomorphic
as leaf-labelled trees, and a restriction keeps the leaves labelled in $Y$ and the vertices above
them, then suppresses every vertex left with a single child. The number $m$ depends only on $c$,
and no relation between the distributions for different numbers of leaves, such as sampling
consistency, is assumed.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Definition 3.1 and Theorem 3.7)][misra2018mast]. -/
public theorem_wanted exchangeable_expect_mast_upper_bound (c : ℝ)
    (hc : Real.exp 1 * Real.sqrt 2 < c) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ P : PMF (RootedBinaryTree (Finset.univ : Finset (Fin n))),
      RootedBinaryTree.IsExchangeable P →
        ∑' T₁, ∑' T₂, P T₁ * P T₂ * (T₁.mast T₂ : ℝ≥0∞) ≤ ENNReal.ofReal (c * Real.sqrt n)

/-- **Blobifications with many blobs.** Consider a rooted binary tree $T$ whose leaves are
labelled bijectively by a finite set $X$ with $n$ elements, and an integer $k$ with
$2 \le k \le n$. Call a clade of $T$ (the set of labels of the leaves below a vertex) a cherry
blob, a nonempty difference $C_1 \setminus C_2$ of two clades an edge blob, and either kind a
blob; a family of pairwise disjoint blobs, each with at least $k$ and at most $2k - 2$ elements,
is called a $k$-blobification of $T$. Then some $k$-blobification of $T$ has at least
$n / (4k)$ members.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§2, Definition 2.1 and Proposition 2.4)][misra2018mast], where the
proposition is stated without a range for $k$; the range $2 \le k \le n$ is that of the ATLAS
roadmap page *Expected maximum agreement subtree of a tree and a random relabelling is order square
root*. -/
public theorem_wanted exists_isBlobification {α : Type*} [DecidableEq α] {X : Finset α}
    (T : RootedBinaryTree X) (k : ℤ) (hk : 2 ≤ k) (hkX : k ≤ X.card) :
    ∃ ℬ : Finset (Finset α), T.IsBlobification k ℬ ∧ (X.card : ℝ) / (4 * k) ≤ ℬ.card

end WantedExt.Biology.ExpectedAgreementSubtreeWanted
