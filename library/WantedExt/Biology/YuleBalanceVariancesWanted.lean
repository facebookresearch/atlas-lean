/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import WantedExt.Biology.YuleSecondMomentWanted

/-!
# Variances of the Sackin and total cophenetic indices under the Yule model

The Sackin index of a rooted binary phylogenetic tree is the sum of the depths of its leaves, and
its total cophenetic index is the sum, over the pairs of distinct leaves, of the depth of their
lowest common ancestor. Cardona, Mir and Rosselló compute their exact variances and their
covariance under the Yule model for every number $n$ of leaves, in terms of the harmonic numbers
$H_n = \sum_{k=1}^n 1/k$ and $H_n^{(2)} = \sum_{k=1}^n 1/k^2$, together with the variance of their
sum and the expansions of the two variances as $n \to \infty$.

The two indices are tree indices (`WantedExt.Biology.YuleSecondMomentWanted.TreeIndex`) on the
rooted binary trees of `MathlibExt.Biology.Phylogenetics.TreeCount.RootedBinaryTree`, and their
moments are taken under the Yule weights of `WantedExt.Biology.YuleSecondMomentWanted`.

## References

* G. Cardona, A. Mir and F. Rosselló, *Exact formulas for the variance of several balance indices
  under the Yule model*, arXiv:1202.6573v2, 2012 (§1, §2.1, §4, §5 and Corollaries 2–6 and 9)
  (not read; unverified).
-/

namespace WantedExt.Biology.YuleBalanceVariancesWanted

open MathlibExt.Biology.Phylogenetics.TreeCount WantedExt.Biology.YuleSecondMomentWanted
open Asymptotics Filter

/-- **Variance of the Sackin and total cophenetic indices under the Yule model.** For a rooted
binary phylogenetic tree $T$, the Sackin index $S(T) = \sum_\ell \delta_T(\ell)$ is the sum, over
the leaves $\ell$ of $T$, of their depths $\delta_T(\ell)$, the number of edges on the path from the
root to $\ell$, and the total cophenetic index $\Phi(T) = \sum_{\{i, j\}} \varphi_T(i, j)$ is the
sum, over the unordered pairs $\{i, j\}$ of distinct leaves of $T$, of the depth $\varphi_T(i, j)$
of their lowest common ancestor; neither depends on how the tree is drawn. Let $S_n$ and $\Phi_n$
be the Sackin index and the total cophenetic index of a rooted binary phylogenetic tree on the
leaves $1, \dots, n$ drawn from the Yule distribution, with expectations $E_Y$, variances
$\sigma_Y^2$ and covariance $\operatorname{Cov}_Y$ taken under the Yule weights, and write
$H_n = \sum_{k=1}^n 1/k$ and $H_n^{(2)} = \sum_{k=1}^n 1/k^2$. For every $n \ge 1$,

$$E_Y(S_n) = 2n(H_n - 1), \qquad E_Y(\Phi_n) = n(n - 1) - 2n(H_n - 1),$$

$$\sigma_Y^2(S_n) = 7n^2 - 4n^2 H_n^{(2)} - 2n H_n - n,$$

$$\sigma_Y^2(\Phi_n) = \frac{1}{12}\left(n^4 - 10n^3 + 131n^2 - 2n\right) - 4n^2 H_n^{(2)}
- 6n H_n,$$

$$\operatorname{Cov}_Y(S_n, \Phi_n) = 4n\left(n H_n^{(2)} + H_n\right)
+ \frac{1}{6}n\left(n^2 - 51n + 2\right),$$

and the sum $\overline\Phi_n = S_n + \Phi_n$ has $E_Y(\overline\Phi_n) = n(n - 1)$ and
$\sigma_Y^2(\overline\Phi_n) = 2\binom{n}{4}$. Moreover, as $n \to \infty$, with $\gamma$ Euler's
constant,

$$\sigma_Y^2(S_n) = \left(7 - \frac{2\pi^2}{3}\right)n^2 + n\left(3 - 2\ln n - 2\gamma\right) - 3
+ O(1/n),$$

$$\sigma_Y^2(\Phi_n) = \frac{n^4}{12} - \frac{5}{6}n^3 + \left(\frac{131}{12} - \frac{2\pi^2}{3}
\right)n^2 - 6n\ln n + \left(\frac{23}{6} - 6\gamma\right)n - 5 + O(1/n).$$

Here $E_Y(I_n^r)$ is the $r$-th Yule moment of a tree index $I$ (`yuleMoment`), the variance is
$E_Y(I_n^2) - E_Y(I_n)^2$, and the covariance of $S_n$ and $\Phi_n$ is
$E_Y(S_n \Phi_n) - E_Y(S_n) E_Y(\Phi_n)$.

Source: G. Cardona, A. Mir and F. Rosselló, *Exact formulas for the variance of several balance
indices under the Yule model*, arXiv:1202.6573v2, 2012 (§2.1, the depth of a node and the
cophenetic value of a pair of leaves; §4, the definition of Sackin's index; §5, the definition of
the total cophenetic index; §1, the means, which it recalls from earlier work; Corollaries 2 and 3
for the Sackin index; Corollaries 4 and 5 for the total cophenetic index; Corollary 6 for the sum;
Corollary 9 for the covariance) (not read; unverified). -/
theorem_wanted yule_sackin_totalCophenetic_variances :
    -- the leaf depths and the cophenetic values of a planar drawing, one entry per leaf and per
    -- unordered pair of distinct leaves
    let leafDepths : PlaneTree ℕ → Multiset ℕ := fun t ↦
      PlaneTree.rec (motive := fun _ ↦ Multiset ℕ) (fun _ ↦ {0})
        (fun _ _ dl dr ↦ (dl + dr).map (· + 1)) t
    let copheneticValues : PlaneTree ℕ → Multiset ℕ := fun t ↦
      PlaneTree.rec (motive := fun _ ↦ Multiset ℕ) (fun _ ↦ 0)
        (fun l r cl cr ↦ (cl + cr).map (· + 1) +
          Multiset.replicate (l.leaves.card * r.leaves.card) 0) t
    -- the two indices on unordered trees: their sums do not depend on the drawing
    let sackinTreeIndex : TreeIndex := fun _ ↦
      RootedBinaryTree.lift (fun t ↦ ((leafDepths t).sum : ℝ)) fun h ↦
        congrArg (fun m : Multiset ℕ ↦ (m.sum : ℝ)) (by
          induction h with
          | root => exact congrArg (Multiset.map (· + 1)) (add_comm _ _)
          | @left _ _ r _ ih => exact congrArg (fun m ↦ (m + leafDepths r).map (· + 1)) ih
          | @right l _ _ _ ih => exact congrArg (fun m ↦ (leafDepths l + m).map (· + 1)) ih)
    let totalCopheneticTreeIndex : TreeIndex := fun _ ↦
      RootedBinaryTree.lift (fun t ↦ ((copheneticValues t).sum : ℝ)) fun h ↦
        congrArg (fun m : Multiset ℕ ↦ (m.sum : ℝ)) (by
          induction h with
          | root l r =>
            change (copheneticValues l + copheneticValues r).map (· + 1) +
                Multiset.replicate (l.leaves.card * r.leaves.card) 0 =
              (copheneticValues r + copheneticValues l).map (· + 1) +
                Multiset.replicate (r.leaves.card * l.leaves.card) 0
            rw [add_comm (copheneticValues l), Nat.mul_comm]
          | @left l l' r h ih =>
            change (copheneticValues l + copheneticValues r).map (· + 1) +
                Multiset.replicate (l.leaves.card * r.leaves.card) 0 =
              (copheneticValues l' + copheneticValues r).map (· + 1) +
                Multiset.replicate (l'.leaves.card * r.leaves.card) 0
            rw [ih, swap_leaves h]
          | @right l r r' h ih =>
            change (copheneticValues l + copheneticValues r).map (· + 1) +
                Multiset.replicate (l.leaves.card * r.leaves.card) 0 =
              (copheneticValues l + copheneticValues r').map (· + 1) +
                Multiset.replicate (l.leaves.card * r'.leaves.card) 0
            rw [ih, swap_leaves h])
    (∀ n : ℕ, 1 ≤ n →
      yuleMoment sackinTreeIndex 1 n = 2 * n * (harmonic n - 1) ∧
      yuleMoment totalCopheneticTreeIndex 1 n = n * (n - 1) - 2 * n * (harmonic n - 1) ∧
      yuleMoment sackinTreeIndex 2 n - yuleMoment sackinTreeIndex 1 n ^ 2 =
        7 * n ^ 2 - 4 * n ^ 2 * (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2) -
          2 * n * harmonic n - n ∧
      yuleMoment totalCopheneticTreeIndex 2 n - yuleMoment totalCopheneticTreeIndex 1 n ^ 2 =
        ((n : ℝ) ^ 4 - 10 * n ^ 3 + 131 * n ^ 2 - 2 * n) / 12 -
          4 * n ^ 2 * (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2) - 6 * n * harmonic n ∧
      yuleMoment (fun X t ↦ sackinTreeIndex X t * totalCopheneticTreeIndex X t) 1 n -
          yuleMoment sackinTreeIndex 1 n * yuleMoment totalCopheneticTreeIndex 1 n =
        4 * n * (n * (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2) + harmonic n) +
          n * ((n : ℝ) ^ 2 - 51 * n + 2) / 6 ∧
      yuleMoment (fun X t ↦ sackinTreeIndex X t + totalCopheneticTreeIndex X t) 1 n =
        n * (n - 1) ∧
      yuleMoment (fun X t ↦ sackinTreeIndex X t + totalCopheneticTreeIndex X t) 2 n -
          yuleMoment (fun X t ↦ sackinTreeIndex X t + totalCopheneticTreeIndex X t) 1 n ^ 2 =
        2 * (n.choose 4 : ℝ)) ∧
    (fun n : ℕ ↦ yuleMoment sackinTreeIndex 2 n - yuleMoment sackinTreeIndex 1 n ^ 2 -
        ((7 - 2 * Real.pi ^ 2 / 3) * n ^ 2 +
          n * (3 - 2 * Real.log n - 2 * Real.eulerMascheroniConstant) - 3)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
    (fun n : ℕ ↦ yuleMoment totalCopheneticTreeIndex 2 n -
        yuleMoment totalCopheneticTreeIndex 1 n ^ 2 -
        ((n : ℝ) ^ 4 / 12 - 5 / 6 * n ^ 3 + (131 / 12 - 2 * Real.pi ^ 2 / 3) * n ^ 2 -
          6 * n * Real.log n + (23 / 6 - 6 * Real.eulerMascheroniConstant) * n - 5)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ))

end WantedExt.Biology.YuleBalanceVariancesWanted
