/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Desire for commitment decomposes the positive states
-/

namespace MathlibExt.Economics.TemptationDrivenPreferences

/-- **Desire for commitment decomposes the positive states.** Let $B$ be a finite nonempty set of
prizes and $\Delta(B) \subseteq \mathbb{R}^B$ the set of lotteries on $B$, the vectors with
nonnegative entries summing to $1$. Expected-utility functions on $\Delta(B)$ are identified with
vectors $w \in \mathbb{R}^B$, the value of $w$ at a lottery $\beta$ being
$\sum_{b \in B} w_b \beta_b$, and $\mathbf 1 \in \mathbb{R}^B$ is the expected-utility function with
value $1$ everywhere. A menu is a closed nonempty subset of $\Delta(B)$. Let $I \ge 1$ and $J \ge 0$
be integers, let $w_1, \dots, w_I$ and $v_1, \dots, v_J$ be expected-utility functions, and let
$\succsim$ be a preference on menus represented by

$$
V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta),
$$

that is, for menus $x$ and $y$, $x \succsim y$ exactly when $V(y) \le V(x)$; each maximum
exists since a menu is compact. Write $u = \sum_i w_i - \sum_j v_j$, so that
$u(\beta) = V(\{\beta\})$ for every lottery $\beta$. Suppose that $\succsim$ satisfies desire for
commitment: every menu $x$ contains some $\alpha$ with $\{\alpha\} \succsim x$. Dekel, Lipman and
Rustichini state that there are scalars $a_i \ge 0$ and $c_i$ for $i = 1, \dots, I$, and
$b_{ij} \ge 0$ for $i = 1, \dots, I$ and $j = 1, \dots, J$, such that $\sum_i a_i = 1$,
$\sum_i b_{ij} = 1$ for every $j$, and

$$
w_i = a_i u + \sum_{j=1}^{J} b_{ij} v_j + c_i \mathbf 1 \qquad \text{for every } i.
$$

The source writes positive scalars, while the page states $a_i \ge 0$ and $b_{ij} \ge 0$ and
assumes $I \ge 1$. When $J = 0$ there are no scalars $b_{ij}$ and no conditions on them.

Source: as stated on the repository page
[Desire for commitment decomposes the positive states](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/choice-and-utility/menu-preferences-and-temptation/temptation-driven-preferences/desire-for-commitment-decomposes-positive-states.md),
which credits [E. Dekel, B. L. Lipman and A. Rustichini, *Temptation-driven preferences*
(Appendix D, Lemma 6 and its proof)][dekel2009temptation] (not read; unverified). -/
public theorem_wanted exists_decomposition_of_desireForCommitment {B : Type*} [Fintype B]
    [Nonempty B] {I J : ℕ} (hI : 1 ≤ I) (w : Fin I → B → ℝ) (v : Fin J → B → ℝ)
    (pref : Set (B → ℝ) → Set (B → ℝ) → Prop) :
    let IsMenu : Set (B → ℝ) → Prop := fun x =>
      x ⊆ {β | (∀ b, 0 ≤ β b) ∧ ∑ b, β b = 1} ∧ IsClosed x ∧ x.Nonempty
    let V : Set (B → ℝ) → ℝ := fun x =>
      ∑ i, sSup ((fun β => ∑ b, w i b * β b) '' x) - ∑ j, sSup ((fun β => ∑ b, v j b * β b) '' x)
    let u : B → ℝ := ∑ i, w i - ∑ j, v j
    (∀ x y, IsMenu x → IsMenu y → (pref x y ↔ V y ≤ V x)) →
    (∀ x, IsMenu x → ∃ α ∈ x, pref {α} x) →
    ∃ (a c : Fin I → ℝ) (b : Fin I → Fin J → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ i j, 0 ≤ b i j) ∧ ∑ i, a i = 1 ∧ (∀ j, ∑ i, b i j = 1) ∧
        ∀ i, w i = a i • u + ∑ j, b i j • v j + c i • (1 : B → ℝ)

end MathlibExt.Economics.TemptationDrivenPreferences
