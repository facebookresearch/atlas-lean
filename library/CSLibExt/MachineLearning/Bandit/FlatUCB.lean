/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TreeSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Flat UCB, a bandit tree search that runs UCB on the leaves

Flat UCB is the bandit tree search on the binary tree of depth $D$ whose bound of a leaf $i$ visited
$n_i \ge 1$ times is $B_i = X_{i,n_i} + \sqrt{\log(1/\beta_{n_i})/(2 n_i)}$, with $D \ge 1$,
$0 < \beta < 1$ and $\beta_n = \beta/(2^{D+1} n(n+1))$, and whose bound of a node that is not a leaf
is the larger of the bounds of its two children. A trajectory thus ends at a leaf of largest bound:
Flat UCB runs a UCB algorithm on the leaves. More generally, in the complete $K$-ary tree, when the
bound of each node is the maximum of the bounds of the leaves below it, a leaf is reached by moving
from every internal node to a child of largest bound exactly when its own bound is maximal.

**Setting.** The tree, the visit counts, the empirical means, the allowed leaves and the bound
$+\infty$ of an unvisited node (`treeBound`) are those of `TreeSearch`. The bounds of Flat UCB take
values in $\mathbb{R} \cup \{+\infty\}$: a node with an unvisited leaf below it has the bound
$+\infty$, also when it is visited, so Flat UCB is a bandit tree search with these bounds, written
with `IsAllowedLeaf`; an unvisited node has the bound $+\infty$, as in `TreeSearch`. The
definitions take any $D$ and $\beta$; the algorithm is meant for $D \ge 1$ and $0 < \beta < 1$.

* `leafMaxBound`: for bounds $\ell$ of the leaves, the bound of a node is the maximum of $\ell$ over
  the leaves below it.
* `leafMaxBound_leaf`, `leafMaxBound_le_of_isChild`, `isGreatest_leafMaxBound`: at a leaf it is
  $\ell$, and at an internal node it is the maximum of the bounds of its children.
* `isAllowedLeaf_leafMaxBound_iff`: a leaf is allowed for these bounds exactly when its bound $\ell$
  is maximal.
* `flatUCBLevel`, `flatUCBLeafValue`, `flatUCBBound`, `IsFlatUCB`: $\beta_n$, the bound of a visited
  leaf, the bounds of Flat UCB and its policies.
* `flatUCBBound_eq_top`, `flatUCBBound_of_visitCount_eq_zero`: a node with an unvisited leaf below
  it, in particular an unvisited node, has the bound $+\infty$.
* `isFlatUCB_iff`: Flat UCB plays, almost surely, a leaf of largest bound.

## References

* P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on Uncertainty in
  Artificial Intelligence (UAI 2007), Section 4, the bound (6) and the sequence $\beta_n$, in
  substance.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.TreeSearch

open Node Finset

section General

variable {K D : ℕ} [NeZero K]

/-- **The maximal bound of a leaf below a node.** For $K \ge 1$, $D \ge 0$ and bounds
$\ell(j) \in \mathbb{R} \cup \{+\infty\}$ of the leaves of the complete $K$-ary tree of depth $D$,
the bound of a node $v$ is $\max_{j \in L(v)} \ell(j)$, the maximum of the bounds of the leaves
below $v$.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Introduced here, as
notation: this definition. -/
noncomputable def leafMaxBound (ℓ : Fin (K ^ D) → WithTop ℝ) (v : Node K D) : WithTop ℝ :=
  (leaves v).sup' (Node.leaves_nonempty v) ℓ

/-- **For $K \ge 1$, $D \ge 0$ and bounds $\ell$ of the leaves, the bound of a leaf $j$ is
$\ell(j)$.**

Source: derived here. -/
theorem leafMaxBound_leaf (ℓ : Fin (K ^ D) → WithTop ℝ) (j : Fin (K ^ D)) :
    leafMaxBound ℓ (leaf j) = ℓ j := by
  simp [leafMaxBound, leaves_leaf]

/-- **For $K \ge 1$, $D \ge 0$ and bounds $\ell$ of the leaves, the bound of a child is at most that
of its parent.**

Source: derived here. -/
theorem leafMaxBound_le_of_isChild (ℓ : Fin (K ^ D) → WithTop ℝ) {c v : Node K D}
    (hc : IsChild c v) : leafMaxBound ℓ c ≤ leafMaxBound ℓ v :=
  sup'_le _ _ fun _ hj => le_sup' ℓ (leaves_subset_of_isChild hc hj)

/-- **For $K \ge 1$, $D \ge 0$, bounds $\ell$ of the leaves and a node $v$ of depth below $D$, the
bound of $v$ is the maximum of the bounds of its children.** For the binary tree, it is the larger
of the bounds of the two children.

Source: derived here. -/
theorem isGreatest_leafMaxBound (ℓ : Fin (K ^ D) → WithTop ℝ) {v : Node K D}
    (hd : (v.1 : ℕ) < D) :
    IsGreatest {x | ∃ c, IsChild c v ∧ leafMaxBound ℓ c = x} (leafMaxBound ℓ v) := by
  refine ⟨?_, fun x ⟨c, hc, hx⟩ => hx ▸ leafMaxBound_le_of_isChild ℓ hc⟩
  obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_sup' (Node.leaves_nonempty v) ℓ
  have hc := isChild_pathNode_of_mem hj hd
  refine ⟨_, hc, le_antisymm (leafMaxBound_le_of_isChild ℓ hc) ?_⟩
  rw [leafMaxBound, hjeq]
  exact le_sup' ℓ (pathNode_mem_leaves j _)

/-- **For $K \ge 1$, $D \ge 0$ and bounds $\ell$ of the leaves, when the bound of each node is the
largest bound of the leaves below it, a leaf $j$ is allowed exactly when $\ell(j') \le \ell(j)$ for
every leaf $j'$.** Moving from every internal node to a child of largest bound ends exactly at the
leaves of largest bound.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Derived here: this
statement. -/
theorem isAllowedLeaf_leafMaxBound_iff (ℓ : Fin (K ^ D) → WithTop ℝ) (j : Fin (K ^ D)) :
    IsAllowedLeaf (leafMaxBound ℓ) j ↔ ∀ j', ℓ j' ≤ ℓ j := by
  constructor
  · intro h j'
    -- the bound of the root is at most that of every node on the path to `j`
    have key : ∀ d (hd : d ≤ D),
        leafMaxBound ℓ root ≤ leafMaxBound ℓ (pathNode j ⟨d, by omega⟩) := by
      intro d
      induction d with
      | zero => intro _; rw [show (⟨0, _⟩ : Fin (D + 1)) = 0 from rfl, pathNode_zero]
      | succ d ih =>
        intro hd
        refine (ih (by omega)).trans (sup'_le _ _ fun j₁ hj₁ => ?_)
        have hpath : pathNode j₁ ⟨d, by omega⟩ = pathNode j ⟨d, by omega⟩ :=
          mem_leaves_iff_pathNode_eq.1 hj₁
        have hc := isChild_pathNode_succ j₁ ⟨d, by omega⟩
        have hpath' : pathNode j₁ (⟨d, by omega⟩ : Fin D).castSucc =
            pathNode j (⟨d, by omega⟩ : Fin D).castSucc := hpath
        rw [hpath'] at hc
        exact (le_sup' ℓ (pathNode_mem_leaves j₁ _)).trans (h ⟨d, by omega⟩ _ hc)
    have h1 := key D le_rfl
    rw [show (⟨D, _⟩ : Fin (D + 1)) = Fin.last D from rfl, pathNode_last, leafMaxBound_leaf] at h1
    exact (le_sup' ℓ (by rw [leaves_root]; exact mem_univ j')).trans h1
  · intro h d c _
    exact (sup'_le _ _ fun j₁ _ => h j₁).trans (le_sup' ℓ (pathNode_mem_leaves j _))

end General

/-- **The confidence levels of Flat UCB.** For $D \ge 0$, a real $\beta$ and $n \ge 0$,
$\beta_n = \beta/(2^{D+1} n(n+1))$. It is $0$ at $n = 0$.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Introduced here, as
notation: this definition. -/
noncomputable def flatUCBLevel (D : ℕ) (β : ℝ) (n : ℕ) : ℝ := β / (2 ^ (D + 1) * (n * (n + 1)))

/-- **The bound of a visited leaf in Flat UCB.** For $D \ge 0$, a real $\beta$, a history $h$ and a
node $v$ visited $n_v$ times in $h$, $X_{v,n_v} + \sqrt{\log(1/\beta_{n_v})/(2 n_v)}$, used at the
leaves; bandit tree search replaces it by $+\infty$ when $n_v = 0$. By Lean's conventions
$x/0 = 0$ and $\log 0 = 0$ it is $0$ when $n_v = 0$, and a negative number under the square root
gives $0$; for $0 < \beta < 1$ and $n_v \ge 1$, $\beta_{n_v} < 1$ and the square root is that of a
positive number.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Introduced here, as
notation: this definition. -/
noncomputable def flatUCBLeafValue (D : ℕ) (β : ℝ) (t : ℕ) (h : History (2 ^ D) t)
    (v : Node 2 D) : ℝ :=
  nodeMean h (visitCount v h) v +
    √(Real.log (1 / flatUCBLevel D β (visitCount v h)) / (2 * visitCount v h))

/-- **The bounds of Flat UCB.** For $D \ge 0$, a real $\beta$ and a history $h$, the bound of a leaf
$j$ is $+\infty$ if $j$ has not been played and $X_{j,n_j} + \sqrt{\log(1/\beta_{n_j})/(2 n_j)}$
otherwise, and the bound of a node is the maximum of the bounds of the leaves below it.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Introduced here, as
notation: this definition. -/
noncomputable def flatUCBBound (D : ℕ) (β : ℝ) {t : ℕ} (h : History (2 ^ D) t) :
    Node 2 D → WithTop ℝ :=
  leafMaxBound fun j => treeBound (flatUCBLeafValue D β) h (leaf j)

/-- **Flat UCB.** For $D \ge 0$ and a real $\beta$, a policy is Flat UCB when, after every history,
it plays almost surely a leaf reached by moving from every internal node to a child of largest
bound, with ties broken in any way; the bound of a node is the largest of the UCB indices of the
leaves below it, $+\infty$ for a leaf that has not been played.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Introduced here, as
notation: this definition. -/
def IsFlatUCB (D : ℕ) (β : ℝ) (π : Policy (2 ^ D)) : Prop :=
  ∀ t (h : History (2 ^ D) t), ∀ᵐ j ∂π.kernel t h, IsAllowedLeaf (flatUCBBound D β h) j

/-- **For $D \ge 0$, a real $\beta$ and a history, a node with an unplayed leaf below it has the
bound $+\infty$.**

Source: derived here. -/
theorem flatUCBBound_eq_top (D : ℕ) (β : ℝ) {t : ℕ} (h : History (2 ^ D) t) {v : Node 2 D}
    {j : Fin (2 ^ D)} (hj : j ∈ leaves v) (h0 : visitCount (leaf j) h = 0) :
    flatUCBBound D β h v = ⊤ := by
  refine top_le_iff.1 ((le_of_eq ?_).trans (le_sup' _ hj))
  simp [treeBound, h0]

/-- **For $D \ge 0$, a real $\beta$ and a history, an unvisited node has the bound $+\infty$**, as
in bandit tree search.

Source: derived here. -/
theorem flatUCBBound_of_visitCount_eq_zero (D : ℕ) (β : ℝ) {t : ℕ} (h : History (2 ^ D) t)
    {v : Node 2 D} (h0 : visitCount v h = 0) : flatUCBBound D β h v = ⊤ := by
  obtain ⟨j, hj⟩ := Node.leaves_nonempty v
  refine flatUCBBound_eq_top D β h hj (Nat.eq_zero_of_le_zero (h0 ▸ ?_))
  unfold visitCount
  refine card_le_card fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and, leaves_leaf, mem_singleton] at hs ⊢
  rw [hs]
  exact hj

/-- **For $D \ge 0$ and a real $\beta$, a policy is Flat UCB exactly when, after every history, it
plays almost surely a leaf of largest bound**: Flat UCB runs a UCB algorithm on the leaves.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 4, in substance. Derived here: this
statement. -/
theorem isFlatUCB_iff (D : ℕ) (β : ℝ) (π : Policy (2 ^ D)) :
    IsFlatUCB D β π ↔ ∀ t (h : History (2 ^ D) t), ∀ᵐ j ∂π.kernel t h, ∀ j',
      treeBound (flatUCBLeafValue D β) h (leaf j') ≤
        treeBound (flatUCBLeafValue D β) h (leaf j) := by
  simp only [IsFlatUCB, flatUCBBound, isAllowedLeaf_leafMaxBound_iff]

end Cslib.MachineLearning.Bandit.TreeSearch
