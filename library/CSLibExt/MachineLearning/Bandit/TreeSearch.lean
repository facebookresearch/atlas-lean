/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition

/-!
# Bandit tree search

Bandit tree search explores a complete tree whose leaves are the arms of a stochastic bandit. In
each round it runs a trajectory that starts at the root and ends at a leaf, moving from each
internal node, a node of depth below $D$, where $D$ is the depth of the leaves, to a child whose
bound is largest, and receives a reward from the leaf it reaches. Coquelin and Munos take a
binary tree of depth $D$; here each internal node has $K \ge 1$ children, the binary tree being
the case $K = 2$.

## Main definitions

* The complete $K$-ary tree of depth $D$: its nodes $(d, p)$ of depth $d \le D$ and index
  $0 \le p < K^d$, the set $L(i)$ of leaves below a node $i$, and the node of each depth on the
  root-to-leaf path.
* The value $\mu_i = \max_{j \in L(i)} \mu_j$ of a node, the largest mean of a leaf below it, and
  its gap $\Delta_i = \mu^* - \mu_i$, where $\mu^*$ is the root's value.
* The visit count $n_i$ of a node in a history, the number of rounds whose trajectory passes
  through it, and the mean $X_{i,s}$ of the rewards of the first $s$ of these rounds.
* The bound of a node after a history, $+\infty$ while no trajectory has passed through it; the
  leaves allowed for given bounds, reached by moving from every internal node to a child of
  largest bound;
  bandit tree search, a policy that plays an allowed leaf in every round, ties being broken in
  any way.
* The pseudo-regret $\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t}$ of a history of $n$ rounds.

## Main statements

* The tree has $\sum_{d=0}^{D} K^d$ nodes, $2^{D+1} - 1$ when $K = 2$; every node of depth below
  $D$ has $K$ children, whose sets of leaves partition its own; a trajectory from the root that
  moves from each internal node to one of its children is determined by the leaf where it
  ends.
* $n_i = \sum_{j \in L(i)} n_j$, and $n_i X_{i,n_i} = \sum_{j \in L(i)} n_j X_{j,n_j}$; the mean
  $X_{i,s}$ does not depend on the number of rounds after which it is read, as long as $i$ has
  been visited at least $s$ times.
* For measurable bounds, a bandit tree search exists, with deterministic tie-breaking; in the
  reward-stack model with a bandit tree search, every round plays an allowed leaf almost surely.
* $\bar R_n = \sum_{t=1}^n \Delta_{I_t} = \sum_j n_j(n) \Delta_j$, the sum running over the
  leaves; and, when all leaf reward laws have finite first moments, its expectation in the
  reward-stack model is the regret $n \mu^* - \mathbb{E}\big[\sum_{t=1}^n X_t\big]$ of the
  policy.

## Conventions

Rounds, leaves and positions in a stack are counted from $0$. The leaves are the nodes of depth
$D$, the leaf $j \in \{0, \dots, K^D - 1\}$ being the node $(D, j)$, and they are the arms of the
bandit. The children of a node $(d, p)$ with $d < D$ are the nodes $(d + 1, Kp + c)$ for
$0 \le c < K$, and the leaf $j$ lies below the node $(d, p)$ when $\lfloor j / K^{D-d} \rfloor = p$.
A history of $n$ rounds lists, for each round, the leaf played and the reward received; the
history of the first $t$ rounds is its restriction to them.

## References

* [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*][coquelin2007tree]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit.TreeSearch

/-- **Nodes of a complete tree.** For natural numbers $K$ and $D$, the complete $K$-ary tree of
depth $D$ has, at each depth $d \in \{0, \dots, D\}$, the $K^d$ nodes $(d, p)$ with
$0 \le p < K^d$. Its root is the node $(0, 0)$ and its leaves are the nodes $(D, j)$ of depth $D$,
numbered by $j \in \{0, \dots, K^D - 1\}$. The binary tree of depth $D$ is the case $K = 2$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], which considers a binary tree of depth $D$, with two actions at
each internal node; here each internal node has $K$ children. -/
abbrev Node (K D : ℕ) : Type := Σ d : Fin (D + 1), Fin (K ^ (d : ℕ))

variable {K D : ℕ}

namespace Node

/- The root, the node of depth `0` and index `0`. -/
def root : Node K D := ⟨⟨0, D.succ_pos⟩, ⟨0, by simp⟩⟩

/- The leaf `j`, the node of depth `D` and index `j`. -/
def leaf (j : Fin (K ^ D)) : Node K D := ⟨Fin.last D, j⟩

/-- **Leaves below a node.** In the complete $K$-ary tree of depth $D$, whose nodes are the pairs
$(d, p)$ with $0 \le d \le D$ and $0 \le p < K^d$ and whose leaves are the nodes $(D, j)$, the set
$L(i)$ of leaves below the node $i = (d, p)$ consists of the leaves $j \in \{0, \dots, K^D - 1\}$
with $\lfloor j / K^{D-d} \rfloor = p$: the leaves of the subtree rooted at $i$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], where $L(i)$ collects the leaves of the subtree starting at $i$, in
a binary tree; here the tree is $K$-ary. -/
def leaves (i : Node K D) : Finset (Fin (K ^ D)) := {j | (j : ℕ) / K ^ (D - i.1) = i.2}

/- `c` is a child of `i`: its depth is one more than that of `i`, and its index divided by `K`,
rounded down, is the index of `i`. -/
def IsChild (c i : Node K D) : Prop := (c.1 : ℕ) = i.1 + 1 ∧ (c.2 : ℕ) / K = i.2

instance (c i : Node K D) : Decidable (IsChild c i) := by
  unfold IsChild; infer_instance

theorem mem_leaves {i : Node K D} {j : Fin (K ^ D)} :
    j ∈ leaves i ↔ (j : ℕ) / K ^ (D - i.1) = i.2 := by
  simp [leaves]

theorem leaves_leaf (j : Fin (K ^ D)) : leaves (leaf j : Node K D) = {j} := by
  ext j'
  simp [mem_leaves, leaf, Fin.ext_iff]

theorem leaves_root : leaves (root : Node K D) = univ := by
  ext j
  simp [mem_leaves, root, Nat.div_eq_zero_iff, j.isLt]

theorem leaves_subset_of_isChild {c i : Node K D} (h : IsChild c i) : leaves c ⊆ leaves i := by
  intro j hj
  rw [mem_leaves] at hj ⊢
  have hc := c.1.isLt
  have h1 := h.1
  rw [← h.2, ← hj, Nat.div_div_eq_div_mul, ← pow_succ,
    show D - c.1 + 1 = D - i.1 by omega]

end Node

open Node

/-! ### Root-to-leaf paths -/

variable [NeZero K]

/-- **Nodes on the path to a leaf.** Let $K \ge 1$ and $D \ge 0$. In the complete $K$-ary tree of
depth $D$, whose nodes are the pairs $(d, p)$ with $0 \le d \le D$ and $0 \le p < K^d$, and for
$0 \le d \le D$, the path from the root to the leaf $j \in \{0, \dots, K^D - 1\}$ meets depth $d$
at the node $(d, \lfloor j / K^{D-d} \rfloor)$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2)][coquelin2007tree], whose trajectories visit nodes $i_0, \dots, i_D$, starting at the
root and ending at a leaf, in a binary tree; here the tree is $K$-ary. -/
def pathNode (j : Fin (K ^ D)) (d : Fin (D + 1)) : Node K D :=
  ⟨d, ⟨(j : ℕ) / K ^ (D - d), by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (Nat.pos_of_ne_zero (NeZero.ne K)) _), ← pow_add,
      show (d : ℕ) + (D - d) = D by have := d.isLt; omega]
    exact j.isLt⟩⟩

/- A leaf lies below a node exactly when that node is the node of its depth on the path to the
leaf. -/
theorem mem_leaves_iff_pathNode_eq {i : Node K D} {j : Fin (K ^ D)} :
    j ∈ leaves i ↔ pathNode j i.1 = i := by
  obtain ⟨d, p⟩ := i
  simp [mem_leaves, pathNode, Fin.ext_iff]

theorem pathNode_mem_leaves (j : Fin (K ^ D)) (d : Fin (D + 1)) : j ∈ leaves (pathNode j d) :=
  mem_leaves_iff_pathNode_eq.2 rfl

theorem pathNode_zero (j : Fin (K ^ D)) : pathNode j 0 = (root : Node K D) := by
  rw [show (0 : Fin (D + 1)) = (root : Node K D).1 from Fin.ext (by simp [root])]
  exact (mem_leaves_iff_pathNode_eq (i := root)).1 (by rw [leaves_root]; exact mem_univ j)

theorem pathNode_last (j : Fin (K ^ D)) : pathNode j (Fin.last D) = (leaf j : Node K D) :=
  (mem_leaves_iff_pathNode_eq (i := leaf j)).1 (by rw [leaves_leaf]; exact mem_singleton_self j)

theorem Node.leaves_nonempty (i : Node K D) : (leaves i).Nonempty := by
  obtain ⟨d, p⟩ := i
  have hpos : 0 < K ^ (D - d) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne K)) _
  have hlt : (p : ℕ) * K ^ (D - d) < K ^ D := by
    calc (p : ℕ) * K ^ (D - d) < K ^ (d : ℕ) * K ^ (D - d) :=
          Nat.mul_lt_mul_of_pos_right p.isLt hpos
      _ = K ^ D := by rw [← pow_add, show (d : ℕ) + (D - d) = D by have := d.isLt; omega]
  exact ⟨⟨_, hlt⟩, by simp [mem_leaves, Nat.mul_div_cancel _ hpos]⟩

theorem isChild_pathNode_succ (j : Fin (K ^ D)) (d : Fin D) :
    IsChild (pathNode j d.succ) (pathNode j d.castSucc) := by
  refine ⟨by simp [pathNode], ?_⟩
  simp only [pathNode, Fin.val_succ, Fin.val_castSucc]
  rw [Nat.div_div_eq_div_mul, ← pow_succ, show D - (d + 1) + 1 = D - d by omega]

theorem isChild_pathNode_of_mem {i : Node K D} {j : Fin (K ^ D)} (hj : j ∈ leaves i)
    (hd : (i.1 : ℕ) < D) : IsChild (pathNode j ⟨i.1 + 1, by omega⟩) i := by
  have h := isChild_pathNode_succ j ⟨i.1, hd⟩
  rwa [show (⟨i.1, hd⟩ : Fin D).castSucc = i.1 from Fin.ext rfl,
    mem_leaves_iff_pathNode_eq.1 hj] at h

/-- **A trajectory is determined by its leaf.** Let $K \ge 1$ and $D \ge 0$, and let
$i_0, \dots, i_D$ be nodes of the complete $K$-ary tree of depth $D$ such that $i_{d+1}$ is a child
of $i_d$ for every $d < D$, where the children of a node $(d, p)$ are the nodes $(d + 1, q)$ with
$\lfloor q / K \rfloor = p$. If $i_D$ is the leaf $j$, then for every $d \le D$ the node $i_d$ is
the node $(d, \lfloor j / K^{D-d} \rfloor)$ of depth $d$ on the path from the root to $j$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2)][coquelin2007tree], whose trajectories start at the root and end at a leaf, each node
after the root being a child of the one before, in a binary tree. That the leaf determines the
trajectory, in the $K$-ary tree, is derived here. -/
theorem eq_pathNode_of_isChild {c : Fin (D + 1) → Node K D} {j : Fin (K ^ D)}
    (hc : ∀ d : Fin D, IsChild (c d.succ) (c d.castSucc)) (hD : c (Fin.last D) = leaf j)
    (d : Fin (D + 1)) : c d = pathNode j d := by
  have key : ∀ d, j ∈ leaves (c d) ∧ ((c d).1 : ℕ) = d := fun d ↦ by
    induction d using Fin.reverseInduction with
    | last => exact ⟨by rw [hD, leaves_leaf]; exact mem_singleton_self j, by rw [hD]; rfl⟩
    | cast d ih =>
      have h1 := (hc d).1
      refine ⟨leaves_subset_of_isChild (hc d) ih.1, ?_⟩
      rw [Fin.val_castSucc]
      have := ih.2
      rw [Fin.val_succ] at this
      omega
  rw [← mem_leaves_iff_pathNode_eq.1 (key d).1, show (c d).1 = d from Fin.ext (key d).2]

theorem eq_of_isChild_of_mem {c c' i : Node K D} (hc : IsChild c i) (hc' : IsChild c' i)
    {j : Fin (K ^ D)} (hj : j ∈ leaves c) (hj' : j ∈ leaves c') : c = c' := by
  rw [← mem_leaves_iff_pathNode_eq.1 hj, ← mem_leaves_iff_pathNode_eq.1 hj',
    show c.1 = c'.1 from Fin.ext (hc.1.trans hc'.1.symm)]

theorem Node.leaves_eq_biUnion {i : Node K D} (hd : (i.1 : ℕ) < D) :
    leaves i = ({c | IsChild c i} : Finset (Node K D)).biUnion leaves := by
  ext j
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun hj ↦ ⟨_, isChild_pathNode_of_mem hj hd, pathNode_mem_leaves j _⟩,
    fun ⟨c, hc, hj⟩ ↦ leaves_subset_of_isChild hc hj⟩

theorem Node.pairwiseDisjoint_leaves (i : Node K D) :
    (({c | IsChild c i} : Finset (Node K D)) : Set (Node K D)).PairwiseDisjoint leaves := by
  intro c hc c' hc' hne
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
  exact Finset.disjoint_left.2 fun j hj hj' ↦ hne (eq_of_isChild_of_mem hc hc' hj hj')

/-! ### Counting nodes and children -/

omit [NeZero K] in
/-- **Number of nodes of a complete tree.** For natural numbers $K$ and $D$, the complete $K$-ary
tree of depth $D$, with $K^d$ nodes at each depth $d \in \{0, \dots, D\}$, has
$\sum_{d=0}^{D} K^d$ nodes.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF p. 3;
Section 3, PDF p. 5)][coquelin2007tree], which counts the $N = 2^{D+1} - 1$ nodes of its binary
tree of depth $D$; the count for the $K$-ary tree is derived here. -/
theorem card_node : Fintype.card (Node K D) = ∑ d ∈ range (D + 1), K ^ d := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun d ↦ K ^ d) (D + 1)

omit [NeZero K] in
/- The binary tree of depth `D` has `2 ^ (D + 1) - 1` nodes. -/
theorem card_node_two : Fintype.card (Node 2 D) = 2 ^ (D + 1) - 1 := by
  rw [card_node]
  have : ∀ m, ∑ d ∈ range m, 2 ^ d + 1 = 2 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; omega
  have h := this (D + 1)
  omega

/- Every node of depth below `D` has `K` children. -/
theorem Node.card_children {i : Node K D} (hd : (i.1 : ℕ) < D) :
    #({c | IsChild c i} : Finset (Node K D)) = K := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hlt : ∀ r : Fin K, K * (i.2 : ℕ) + r < K ^ ((i.1 : ℕ) + 1) := fun r ↦ by
    have := i.2.isLt
    calc K * (i.2 : ℕ) + r < K * (i.2 : ℕ) + K := by omega
      _ = K * ((i.2 : ℕ) + 1) := by ring
      _ ≤ K * K ^ (i.1 : ℕ) := Nat.mul_le_mul_left _ this
      _ = K ^ ((i.1 : ℕ) + 1) := by ring
  suffices #(univ : Finset (Fin K)) = #({c | IsChild c i} : Finset (Node K D)) by
    rw [← this, card_univ, Fintype.card_fin]
  refine card_bij (fun r _ ↦ (⟨⟨i.1 + 1, by omega⟩, ⟨K * i.2 + r, hlt r⟩⟩ : Node K D))
    (fun r _ ↦ ?_) (fun r _ r' _ hrr' ↦ ?_) (fun c hc ↦ ?_)
  · refine mem_filter.2 ⟨mem_univ _, rfl, ?_⟩
    change (K * (i.2 : ℕ) + r) / K = i.2
    rw [Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, add_zero]
  · simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.mk.injEq, true_and] at hrr'
    exact Fin.ext (by omega)
  · obtain ⟨hc1, hc2⟩ := (mem_filter.1 hc).2
    refine ⟨⟨(c.2 : ℕ) % K, Nat.mod_lt _ hK⟩, mem_univ _, ?_⟩
    obtain ⟨⟨cd, hcd⟩, ⟨q, hq⟩⟩ := c
    simp only at hc1 hc2
    subst hc1
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq]
    rw [← hc2]
    exact Nat.div_add_mod q K

/-! ### Values and gaps -/

/-- **Value of a node.** Let $K \ge 1$ and $D \ge 0$, and let $\nu$ be a stochastic bandit whose
$K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$: leaf $j$ has a reward law
$\nu_j$, a probability measure on $\mathbb{R}$, with mean $\mu_j = \int x \, d\nu_j(x)$, taken to
be $0$ when $\nu_j$ has no finite first moment. A node $i$ has the value
$\mu_i = \max_{j \in L(i)} \mu_j$, the largest mean of a leaf below $i$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], which takes for a node of its binary tree the largest value among
the leaves of its subtree, a leaf's value being the mean of its reward law, supported in
$[0, 1]$; here the tree is $K$-ary and the reward laws are any probability measures on
$\mathbb{R}$. -/
noncomputable def nodeValue (ν : StochasticBandit (K ^ D)) (i : Node K D) : ℝ :=
  (leaves i).sup' (leaves_nonempty i) ν.mean

/-- **Gap of a node.** Let $K \ge 1$ and $D \ge 0$, and let $\nu$ be a stochastic bandit whose
$K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$, leaf $j$ having the mean
$\mu_j$ (taken to be $0$ when its reward law has no finite first moment). A node $i$ has the gap
$\Delta_i = \mu^* - \mu_i$, where $\mu_i = \max_{j \in L(i)} \mu_j$ is the value of $i$ and
$\mu^*$ is the root's value.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF p. 3, and
Section 6, PDF p. 8)][coquelin2007tree], which writes $\Delta_j = \mu^* - \mu_j$ for a leaf $j$
and calls a node $i$ sub-optimal when $\Delta_i > 0$, in a binary tree with leaf rewards in
$[0, 1]$; here the tree is $K$-ary and the reward laws are any probability measures on
$\mathbb{R}$. -/
noncomputable def nodeGap (ν : StochasticBandit (K ^ D)) (i : Node K D) : ℝ :=
  nodeValue ν root - nodeValue ν i

variable (ν : StochasticBandit (K ^ D))

theorem nodeValue_leaf (j : Fin (K ^ D)) : nodeValue ν (leaf j) = ν.mean j :=
  le_antisymm (sup'_le _ _ fun j' hj' ↦ by rw [leaves_leaf, mem_singleton] at hj'; rw [hj'])
    (le_sup' ν.mean (by rw [leaves_leaf]; exact mem_singleton_self j))

theorem nodeValue_root : nodeValue ν (root : Node K D) = ν.maxMean := by
  refine le_antisymm (sup'_le _ _ fun j _ ↦ ν.mean_le_maxMean j) ?_
  obtain ⟨j, hj⟩ := ν.exists_mean_eq_maxMean
  rw [← hj]
  exact le_sup' ν.mean (by rw [leaves_root]; exact mem_univ j)

theorem nodeGap_nonneg (i : Node K D) : 0 ≤ nodeGap ν i := by
  rw [nodeGap, nodeValue_root, sub_nonneg]
  exact sup'_le _ _ fun j _ ↦ ν.mean_le_maxMean j

theorem nodeGap_leaf (j : Fin (K ^ D)) : nodeGap ν (leaf j) = ν.maxMean - ν.mean j := by
  rw [nodeGap, nodeValue_root, nodeValue_leaf]

/- A node is optimal, of gap `0`, exactly when an optimal leaf lies below it. -/
theorem nodeGap_eq_zero_iff (i : Node K D) :
    nodeGap ν i = 0 ↔ ∃ j ∈ leaves i, ν.mean j = ν.maxMean := by
  rw [nodeGap, nodeValue_root, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_sup' (leaves_nonempty i) ν.mean
    exact ⟨j, hj, by rw [← hjeq, ← nodeValue, h]⟩
  · rintro ⟨j, hj, hjeq⟩
    refine le_antisymm ?_ (sup'_le _ _ fun j _ ↦ ν.mean_le_maxMean j)
    rw [← hjeq]
    exact le_sup' ν.mean hj

/-! ### Visit counts -/

/-- **Visit count of a node.** Let $K, D, n \ge 0$, and let
$h = ((a_1, y_1), \dots, (a_n, y_n))$ be a history of $n$ rounds of the bandit whose arms are the
leaves of the complete $K$-ary tree of depth $D$: round $t$ plays the leaf $a_t$ and receives the
reward $y_t \in \mathbb{R}$. The visit count $n_i(h)$ of a node $i$ counts the rounds $t$
with $a_t \in L(i)$, the rounds whose trajectory, the path from the root to the leaf $a_t$,
passes through $i$. For the history of the first $t$ rounds it is the number $n_i(t)$ of rounds
among $1, \dots, t$ whose trajectory passes through $i$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF pp. 2
and 3)][coquelin2007tree], where the visit count of each node of a trajectory goes up by one once
the trajectory is run, and $n_i(t)$ counts the visits of node $i$ up to time $t$, in a binary
tree; here the tree is $K$-ary. -/
def visitCount {n : ℕ} (i : Node K D) (h : History (K ^ D) n) : ℕ := #{t | (h t).1 ∈ leaves i}

omit [NeZero K] in
/-- **Visit count of a node from those of its leaves.** Let $K, D, n \ge 0$ and let $h$ be a
history of $n$ rounds of the bandit whose arms are the leaves of the complete $K$-ary tree of
depth $D$. For every node $i$, the number $n_i(h)$ of rounds of $h$ whose trajectory passes
through $i$ is $\sum_{j \in L(i)} n_j(h)$, where $n_j(h)$ is the number of rounds of $h$ that play
the leaf $j$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 4)][coquelin2007tree], whose formula for the empirical mean of a node of its binary tree
weighs the mean of each leaf below it by its number of visits; this identity for the counts, in
the $K$-ary tree, is derived here. -/
theorem visitCount_eq_sum_pullCount {n : ℕ} (i : Node K D) (h : History (K ^ D) n) :
    visitCount i h = ∑ j ∈ leaves i, pullCount j h := by
  rw [visitCount, card_eq_sum_card_fiberwise (f := fun t ↦ (h t).1)
    (s := ({t | (h t).1 ∈ leaves i} : Finset (Fin n))) (t := leaves i)
    fun t ht ↦ (mem_filter.1 ht).2]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [pullCount, filter_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ hj, h'⟩⟩

omit [NeZero K] in
theorem visitCount_leaf {n : ℕ} (j : Fin (K ^ D)) (h : History (K ^ D) n) :
    visitCount (leaf j) h = pullCount j h := by
  rw [visitCount_eq_sum_pullCount, leaves_leaf, sum_singleton]

omit [NeZero K] in
theorem visitCount_root {n : ℕ} (h : History (K ^ D) n) : visitCount root h = n := by
  simp [visitCount, leaves_root]

/- The visit count of a node of depth below `D` is the sum of those of its children. -/
theorem visitCount_eq_sum_children {n : ℕ} {i : Node K D} (hd : (i.1 : ℕ) < D)
    (h : History (K ^ D) n) :
    visitCount i h = ∑ c ∈ ({c | IsChild c i} : Finset (Node K D)), visitCount c h := by
  rw [visitCount_eq_sum_pullCount, leaves_eq_biUnion hd, sum_biUnion (pairwiseDisjoint_leaves i)]
  exact sum_congr rfl fun c _ ↦ (visitCount_eq_sum_pullCount c h).symm

omit [NeZero K] in
theorem measurable_visitCount {n : ℕ} (i : Node K D) :
    Measurable (visitCount i : History (K ^ D) n → ℕ) := by
  rw [show (visitCount i : History (K ^ D) n → ℕ) = fun h ↦ ∑ j ∈ leaves i, pullCount j h from
    funext (visitCount_eq_sum_pullCount i)]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_pullCount j

omit [NeZero K] in
/- The visit count of `i` over the first `t ≤ n` rounds of `h` is the number of rounds `s < t`
of `h` whose leaf lies below `i`. -/
private theorem visitCount_take {n t : ℕ} (ht : t ≤ n) (i : Node K D) (h : History (K ^ D) n) :
    visitCount i (Fin.take t ht h) = #{s : Fin n | (s : ℕ) < t ∧ (h s).1 ∈ leaves i} := by
  rw [visitCount]
  refine card_bij (fun s _ ↦ Fin.castLE ht s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨s.isLt, by simpa [Fin.take_apply] using hs⟩
  · intro a _ b _ hab
    exact Fin.castLE_injective ht hab
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    simpa [Fin.take_apply] using hs.2

omit [NeZero K] in
private theorem visitCount_take_le {n t t' : ℕ} (ht : t ≤ t') (ht' : t' ≤ n) (i : Node K D)
    (h : History (K ^ D) n) :
    visitCount i (Fin.take t (ht.trans ht') h) ≤ visitCount i (Fin.take t' ht' h) := by
  rw [visitCount_take, visitCount_take]
  exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.trans_le ht, hs.2⟩

omit [NeZero K] in
private theorem visitCount_take_lt {n : ℕ} {i : Node K D} {h : History (K ^ D) n} {u : Fin n}
    (hu : (h u).1 ∈ leaves i) : visitCount i (Fin.take u u.isLt.le h) < visitCount i h := by
  rw [visitCount_take, visitCount]
  refine card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.2
  · have := hsub (show u ∈ _ by simp [hu])
    simp at this

/-! ### Rewards and empirical means of a node -/

/- The reward of the `(m + 1)`-th round of `h` whose leaf lies below `i`, and `0` if there is
none. -/
def visitReward {n : ℕ} (i : Node K D) (h : History (K ^ D) n) (m : ℕ) : ℝ :=
  ∑ u : Fin n,
    if (h u).1 ∈ leaves i ∧ visitCount i (Fin.take u u.isLt.le h) = m then (h u).2 else 0

/-- **Empirical mean of a node.** Let $K, D, n \ge 0$, let $h$ be a history of $n$ rounds of the
bandit whose arms are the leaves of the complete $K$-ary tree of depth $D$, fix a node $i$ and
let $s \ge 0$. For $m \ge 0$ let $r_m(i, h)$ be the reward of the $(m + 1)$-th round of $h$ whose
leaf lies below $i$, that is whose trajectory passes through $i$, and $0$ if there is none. The
first $s$ rewards of $i$ have the empirical mean

$$X_{i,s}(h) = \frac{1}{s} \sum_{m=0}^{s-1} r_m(i, h)$$

for $s \ge 1$, and $0$ for $s = 0$. For $1 \le s \le n_i(h)$ it is the mean of the rewards of the
first $s$ rounds of $h$ whose trajectory passes through $i$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF pp. 2
and 4)][coquelin2007tree], where $X_{i,n_i}$ averages the rewards, in $[0, 1]$, collected along the
trajectories that went through node $i$ of its binary tree; here the tree is $K$-ary and the
rewards are any real numbers, and the value $0$ for $s = 0$, which the source does not define, is
a convention. -/
noncomputable def nodeMean {n : ℕ} (h : History (K ^ D) n) (s : ℕ) (i : Node K D) : ℝ :=
  (∑ m ∈ range s, visitReward i h m) / s

omit [NeZero K] in
theorem visitReward_leaf {n : ℕ} (j : Fin (K ^ D)) (h : History (K ^ D) n) (m : ℕ) :
    visitReward (leaf j) h m = nthReward j h m := by
  simp only [visitReward, nthReward, visitCount_leaf, leaves_leaf, mem_singleton]

omit [NeZero K] in
theorem nodeMean_leaf {n : ℕ} (j : Fin (K ^ D)) (h : History (K ^ D) n) (s : ℕ) :
    nodeMean h s (leaf j) = histMean h s j := by
  simp only [nodeMean, histMean, visitReward_leaf]

omit [NeZero K] in
/- The rewards of the first `visitCount i h` rounds through `i` are all the rewards of the rounds
of `h` whose leaf lies below `i`. -/
private theorem sum_visitReward {n : ℕ} (i : Node K D) (h : History (K ^ D) n) :
    ∑ m ∈ range (visitCount i h), visitReward i h m =
      ∑ u : Fin n, if (h u).1 ∈ leaves i then (h u).2 else 0 := by
  simp only [visitReward]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hu : (h u).1 ∈ leaves i
  · simp only [hu, true_and, ite_true]
    rw [sum_ite_eq (range (visitCount i h)) (visitCount i (Fin.take u u.isLt.le h))
      fun _ ↦ (h u).2]
    simp [mem_range.2 (visitCount_take_lt hu)]
  · simp [hu]

omit [NeZero K] in
/-- **Empirical mean of a node from those of its leaves.** Let $K, D, n \ge 0$ and let $h$ be a
history of $n$ rounds of the bandit whose arms are the leaves of the complete $K$-ary tree of
depth $D$. For every node $i$,

$$n_i(h) \, X_{i, n_i(h)}(h) = \sum_{j \in L(i)} n_j(h) \, X_{j, n_j(h)}(h),$$

where $n_i(h)$ is the number of rounds of $h$ whose trajectory passes through $i$, $n_j(h)$ the
number of rounds that play the leaf $j$, $X_{i,s}(h)$ the mean of the rewards of the first $s$
rounds through $i$ and $X_{j,s}(h)$ the mean of the first $s$ rewards of the leaf $j$, a mean of
$0$ rewards being $0$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 4)][coquelin2007tree], which writes
$X_{i,n_i} = \frac{1}{n_i} \sum_{j \in L(i)} n_j X_{j,n_j}$ in a binary tree with rewards in
$[0, 1]$; the form multiplied out by $n_i$, which also holds for an unvisited node, in the $K$-ary
tree with any real rewards, is derived here. -/
theorem visitCount_mul_nodeMean {n : ℕ} (i : Node K D) (h : History (K ^ D) n) :
    (visitCount i h : ℝ) * nodeMean h (visitCount i h) i =
      ∑ j ∈ leaves i, (pullCount j h : ℝ) * histMean h (pullCount j h) j := by
  have key : ∀ i' : Node K D, (visitCount i' h : ℝ) * nodeMean h (visitCount i' h) i' =
      ∑ u : Fin n, if (h u).1 ∈ leaves i' then (h u).2 else 0 := fun i' ↦ by
    rw [nodeMean, mul_div_assoc', sum_visitReward]
    rcases eq_or_ne (visitCount i' h) 0 with h0 | h0
    · have hz : ∀ u : Fin n, (h u).1 ∉ leaves i' := fun u hu ↦
        absurd (visitCount_take_lt hu) (by rw [h0]; exact Nat.not_lt_zero _)
      simp [hz, h0]
    · exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h0)
  have hleaf : ∀ j, (pullCount j h : ℝ) * histMean h (pullCount j h) j =
      ∑ u : Fin n, if (h u).1 = j then (h u).2 else 0 := fun j ↦ by
    rw [← visitCount_leaf, ← nodeMean_leaf, key]
    simp [leaves_leaf]
  rw [key, sum_congr rfl fun j _ ↦ hleaf j, sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_ite_eq (leaves i) (h u).1 fun _ ↦ (h u).2]

omit [NeZero K] in
private theorem visitReward_take {n t : ℕ} (ht : t ≤ n) (i : Node K D) (h : History (K ^ D) n)
    {m : ℕ} (hm : m < visitCount i (Fin.take t ht h)) :
    visitReward i (Fin.take t ht h) m = visitReward i h m := by
  unfold visitReward
  rw [← sum_filter_add_sum_filter_not univ (fun u : Fin n ↦ (u : ℕ) < t)]
  have hzero : ∑ u ∈ ({u | ¬(u : ℕ) < t} : Finset (Fin n)),
      (if (h u).1 ∈ leaves i ∧ visitCount i (Fin.take u u.isLt.le h) = m then (h u).2 else 0) =
        0 := by
    refine sum_eq_zero fun u hu ↦ ite_eq_right_iff.2 fun ⟨_, hcount⟩ ↦ ?_
    have hu' : t ≤ u := not_lt.1 (mem_filter.1 hu).2
    have := visitCount_take_le hu' u.isLt.le i h
    omega
  rw [hzero, add_zero]
  refine sum_bij (fun u _ ↦ Fin.castLE ht u) (fun u _ ↦ by simp) (fun a _ b _ hab ↦
    Fin.castLE_injective ht hab) (fun u hu ↦ ⟨⟨u, (mem_filter.1 hu).2⟩, mem_univ _, rfl⟩)
    fun u _ ↦ ?_
  simp only [Fin.take_apply, Fin.take_take]
  rfl

omit [NeZero K] in
/-- **The empirical mean of a node does not depend on the horizon.** Let $K, D \ge 0$, let
$t \le n$, let $h$ be a history of $n$ rounds of the bandit whose arms are the leaves of the
complete $K$-ary tree of depth $D$, and let $h_t$ be the history of its first $t$ rounds. For
every node $i$ and every $s \le n_i(h_t)$, where $n_i(h_t)$ is the number of rounds among the first
$t$ whose trajectory passes through $i$, the mean $X_{i,s}$ of the rewards of the first $s$ rounds
through $i$ is the same whether it is read off $h_t$ or off $h$: $X_{i,s}(h_t) = X_{i,s}(h)$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF pp. 2
and 4)][coquelin2007tree], which writes $X_{i,n_i}$ for the empirical mean of node $i$ after its
$n_i$ visits, without naming the time, in a binary tree with rewards in $[0, 1]$; this
independence of the horizon, in the $K$-ary tree with any real rewards, is derived here. -/
theorem nodeMean_take {n t : ℕ} (ht : t ≤ n) (i : Node K D) (h : History (K ^ D) n) {s : ℕ}
    (hs : s ≤ visitCount i (Fin.take t ht h)) :
    nodeMean (Fin.take t ht h) s i = nodeMean h s i := by
  unfold nodeMean
  congr 1
  exact sum_congr rfl fun m hm ↦ visitReward_take ht i h ((mem_range.1 hm).trans_le hs)

/-! ### Bounds and allowed leaves -/

/-- **Bound of a node.** Let $K, D \ge 0$, and let $B$ assign to each $t \ge 0$, each history $h$
of $t$ rounds of the bandit whose arms are the leaves of the complete $K$-ary tree of depth $D$,
and each node $i$ a real number $B_t(h, i)$, computed from the $t$ rounds already played. The
bound of $i$ after $h$ is $+\infty$ when no round of $h$ has a trajectory through $i$, that is
when $n_i(h) = 0$, and $B_t(h, i)$ otherwise: an element of $\mathbb{R} \cup \{+\infty\}$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2)][coquelin2007tree], where each child $j$ of the current node of its binary tree gets a
bound indexed by the visit counts of $j$ and of its parent; here the tree is $K$-ary, the bounds
are any real functions of the history, and an unvisited node, whose bound the source leaves
undefined, has the bound $+\infty$. -/
def treeBound (B : ∀ t, History (K ^ D) t → Node K D → ℝ) {t : ℕ} (h : History (K ^ D) t)
    (i : Node K D) : WithTop ℝ :=
  if visitCount i h = 0 then ⊤ else (B t h i : WithTop ℝ)

/-- **Leaves allowed for given bounds.** Let $K \ge 1$ and $D \ge 0$, and let $b$ assign to each
node of the complete $K$-ary tree of depth $D$ an element of $\mathbb{R} \cup \{+\infty\}$. Let
$i_0, \dots, i_D$, with $i_d = (d, \lfloor j / K^{D-d} \rfloor)$, be the path from the root to the
leaf $j \in \{0, \dots, K^D - 1\}$. The leaf $j$ is allowed for $b$ when, for every $d < D$, the
node $i_{d+1}$ has the largest value of $b$ among the children of $i_d$: $b(c) \le b(i_{d+1})$ for
every child $c$ of $i_d$, the children of a node $(d, p)$ being the nodes $(d + 1, q)$ with
$\lfloor q / K \rfloor = p$. Among children of equal largest value any one may be on the path, so
that several leaves can be allowed; when $D = 0$, the only leaf, the root, is allowed.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2)][coquelin2007tree], where, for $d = 1, \dots, D$, the trajectory moves from its node of
depth $d - 1$ to a child with the largest bound, any one of them when several have it, in a
binary tree; here the tree is $K$-ary. -/
def IsAllowedLeaf (b : Node K D → WithTop ℝ) (j : Fin (K ^ D)) : Prop :=
  ∀ d : Fin D, ∀ c, IsChild c (pathNode j d.castSucc) → b c ≤ b (pathNode j d.succ)

/- Descending from a node of depth `D - m` to a child of largest bound, `m` times, reaches a leaf
below it that satisfies the condition of allowed leaves at every depth from that of the node. -/
private theorem exists_mem_leaves_allowed (b : Node K D → WithTop ℝ) :
    ∀ (m : ℕ) (i : Node K D), (i.1 : ℕ) + m = D → ∃ j ∈ leaves i, ∀ d : Fin D, (i.1 : ℕ) ≤ d →
      ∀ c, IsChild c (pathNode j d.castSucc) → b c ≤ b (pathNode j d.succ)
  | 0, i, hi => by
    obtain ⟨j, hj⟩ := leaves_nonempty i
    exact ⟨j, hj, fun d hd ↦ absurd d.isLt (by omega)⟩
  | m + 1, i, hi => by
    have hd : (i.1 : ℕ) < D := by omega
    obtain ⟨j0, hj0⟩ := leaves_nonempty i
    obtain ⟨c, hcS, hcmax⟩ := ({c | IsChild c i} : Finset (Node K D)).exists_max_image b
      ⟨_, mem_filter.2 ⟨mem_univ _, isChild_pathNode_of_mem hj0 hd⟩⟩
    have hc : IsChild c i := (mem_filter.1 hcS).2
    have hc1 := hc.1
    obtain ⟨j, hjc, hj⟩ := exists_mem_leaves_allowed b m c (by omega)
    have hji : j ∈ leaves i := leaves_subset_of_isChild hc hjc
    refine ⟨j, hji, fun d hid c' hc' ↦ ?_⟩
    rcases hid.lt_or_eq with hlt | heq
    · exact hj d (by omega) c' hc'
    · have h1 : pathNode j d.castSucc = i := by
        rw [show d.castSucc = i.1 from Fin.ext heq.symm]
        exact mem_leaves_iff_pathNode_eq.1 hji
      have h2 : pathNode j d.succ = c := by
        rw [show d.succ = c.1 from Fin.ext (by simp [hc1, heq])]
        exact mem_leaves_iff_pathNode_eq.1 hjc
      rw [h1] at hc'
      rw [h2]
      exact hcmax c' (mem_filter.2 ⟨mem_univ _, hc'⟩)

/- For all values of the nodes, some leaf is allowed: from the root, move from every internal node
to a child of largest value. -/
theorem exists_isAllowedLeaf (b : Node K D → WithTop ℝ) : ∃ j, IsAllowedLeaf b j := by
  obtain ⟨j, -, hj⟩ := exists_mem_leaves_allowed b D root (by simp [root])
  exact ⟨j, fun d c hc ↦ hj d (by simp [root]) c hc⟩

omit [NeZero K] in
/- Comparing two bounds: the bound of `c` is at most that of `c'` when `c'` is unvisited, or when
both are visited and the real bound of `c` is at most that of `c'`. -/
private theorem treeBound_le_iff (B : ∀ t, History (K ^ D) t → Node K D → ℝ) {t : ℕ}
    (h : History (K ^ D) t) (c c' : Node K D) :
    treeBound B h c ≤ treeBound B h c' ↔
      visitCount c' h = 0 ∨ (visitCount c h ≠ 0 ∧ B t h c ≤ B t h c') := by
  unfold treeBound
  by_cases h' : visitCount c' h = 0 <;> by_cases hc : visitCount c h = 0 <;> simp [h', hc]

/- For bounds measurable in the history, the histories after which a given leaf is allowed form
a measurable set. -/
theorem measurableSet_isAllowedLeaf {B : ∀ t, History (K ^ D) t → Node K D → ℝ}
    (hB : ∀ t i, Measurable fun h : History (K ^ D) t ↦ B t h i) (t : ℕ) (j : Fin (K ^ D)) :
    MeasurableSet {h : History (K ^ D) t | IsAllowedLeaf (treeBound B h) j} := by
  simp only [IsAllowedLeaf, Set.ofPred_forall]
  refine MeasurableSet.iInter fun d ↦ MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦ ?_
  simp only [treeBound_le_iff, Set.ofPred_or, Set.ofPred_and]
  exact ((measurable_visitCount _) (measurableSet_singleton 0)).union
    (((measurable_visitCount c) (measurableSet_singleton 0)).compl.inter
      (measurableSet_le (hB t c) (hB t _)))

/- A leaf allowed after every history, the first one in the order of the leaves, as a measurable
function of the history when the bounds are. -/
private theorem exists_measurable_isAllowedLeaf {B : ∀ t, History (K ^ D) t → Node K D → ℝ}
    (hB : ∀ t i, Measurable fun h : History (K ^ D) t ↦ B t h i) (t : ℕ) :
    ∃ f : History (K ^ D) t → Fin (K ^ D), Measurable f ∧
      ∀ h, IsAllowedLeaf (treeBound B h) (f h) := by
  classical
  let S : History (K ^ D) t → Finset (Fin (K ^ D)) := fun h ↦ {j | IsAllowedLeaf (treeBound B h) j}
  have hS : ∀ h, (S h).Nonempty := fun h ↦
    let ⟨j, hj⟩ := exists_isAllowedLeaf (treeBound B h); ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  refine ⟨fun h ↦ (S h).min' (hS h), measurable_to_countable' fun j ↦ ?_,
    fun h ↦ (mem_filter.1 ((S h).min'_mem (hS h))).2⟩
  have : (fun h ↦ (S h).min' (hS h)) ⁻¹' {j} = {h | IsAllowedLeaf (treeBound B h) j} ∩
      ⋂ j' ∈ ({j' | j' < j} : Finset (Fin (K ^ D))),
        {h | IsAllowedLeaf (treeBound B h) j'}ᶜ := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff, mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨(mem_filter.1 ((S h).min'_mem (hS h))).2, fun j' hj' hj'S ↦
        absurd ((S h).min'_le j' (mem_filter.2 ⟨mem_univ _, hj'S⟩)) (not_le.2 hj')⟩
    · rintro ⟨hj, hlt⟩
      refine le_antisymm ((S h).min'_le j (mem_filter.2 ⟨mem_univ _, hj⟩)) (not_lt.1 fun h' ↦ ?_)
      exact hlt _ h' (mem_filter.1 ((S h).min'_mem (hS h))).2
  rw [this]
  exact (measurableSet_isAllowedLeaf hB t j).inter (Finset.measurableSet_biInter _ fun j' _ ↦
    (measurableSet_isAllowedLeaf hB t j').compl)

/-! ### Bandit tree search -/

/-- **Bandit tree search.** Let $K \ge 1$ and $D \ge 0$, and consider the stochastic bandit whose
$K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$. Let $B$ assign a real number
$B_t(h, i)$ to each $t \ge 0$, each history $h$ of $t$ rounds and each node $i$, and let the bound
of $i$ after $h$ be $+\infty$ if no round of $h$ has a trajectory through $i$ and $B_t(h, i)$
otherwise. A policy $\pi$, given by probability kernels $\pi_t$ from the histories of $t$ rounds to
the leaves, is a bandit tree search for $B$ when, for every $t \ge 0$ and every history $h$ of $t$
rounds, $\pi_t(h)$ gives probability $1$ to the leaves allowed for the bounds after $h$: the
leaves reached by a trajectory $i_0, \dots, i_D$ from the root such that, for every $d < D$, the
node $i_{d+1}$ has the largest bound among the children of $i_d$. Ties between children of equal
largest bound may be broken in any way, also depending on the history or at random.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2)][coquelin2007tree], where, for $d = 1, \dots, D$, the $n$-th trajectory moves from its
node of depth $d - 1$ to a child of largest bound, any one of them in case of ties, and the leaf
it reaches yields a reward in $[0, 1]$, in a binary tree whose bounds come from the visit counts
and the empirical means; here the tree is $K$-ary, the rewards in a history are any real numbers,
the bounds are any real functions of the history, and an unvisited node, whose bound the source
leaves undefined, has the bound $+\infty$. -/
def IsBanditTreeSearch (B : ∀ t, History (K ^ D) t → Node K D → ℝ) (π : Policy (K ^ D)) : Prop :=
  ∀ t (h : History (K ^ D) t), ∀ᵐ j ∂π.kernel t h, IsAllowedLeaf (treeBound B h) j

/- A deterministic policy that plays an allowed leaf after every history is a bandit tree
search. -/
theorem isBanditTreeSearch_of_deterministic {B : ∀ t, History (K ^ D) t → Node K D → ℝ}
    {π : Policy (K ^ D)} {f : ∀ t, History (K ^ D) t → Fin (K ^ D)} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hallowed : ∀ t h, IsAllowedLeaf (treeBound B h) (f t h)) : IsBanditTreeSearch B π := by
  intro t h
  rw [hπ t, Kernel.deterministic_apply, ae_dirac_iff (MeasurableSet.of_discrete)]
  exact hallowed t h

/-- **Existence of a bandit tree search.** Let $K \ge 1$ and $D \ge 0$, and let $B$ assign a real
number $B_t(h, i)$ to each $t \ge 0$, each history $h$ of $t$ rounds of the bandit whose arms are
the leaves of the complete $K$-ary tree of depth $D$, and each node $i$, measurably in $h$ for
fixed $t$ and $i$. Then there are measurable maps $f_t$ from the histories of $t$ rounds to the
leaves such that, for every history $h$ of $t$ rounds, the leaf $f_t(h)$ is reached by a
trajectory from the root that moves from every node of depth below $D$ to a child of largest
bound after $h$, the bound of a node being $+\infty$ while no round of $h$ passes through it; the
deterministic policy that plays $f_t(h)$ after $h$ is then a bandit tree search for $B$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, Algorithm 1,
PDF p. 2, and Section 2, PDF p. 4)][coquelin2007tree], which runs such trajectories in a binary
tree, allows any child among ties (Algorithm 1, PDF p. 2) and, in its example of Section 2, fixes
one rule among ties for the first visits of a node (PDF p. 4); the existence of a rule that is
measurable in the history, in the $K$-ary tree, is derived here. -/
theorem exists_isBanditTreeSearch {B : ∀ t, History (K ^ D) t → Node K D → ℝ}
    (hB : ∀ t i, Measurable fun h : History (K ^ D) t ↦ B t h i) :
    ∃ f : ∀ t, History (K ^ D) t → Fin (K ^ D), ∃ hf : ∀ t, Measurable (f t),
      (∀ t h, IsAllowedLeaf (treeBound B h) (f t h)) ∧
      IsBanditTreeSearch B ⟨fun t ↦ Kernel.deterministic (f t) (hf t), fun _ ↦ inferInstance⟩ := by
  choose f hf hallowed using exists_measurable_isAllowedLeaf hB
  exact ⟨f, hf, hallowed, isBanditTreeSearch_of_deterministic hf (fun _ ↦ rfl) hallowed⟩

/-- **A bandit tree search plays allowed leaves in the reward-stack model.** Let $K \ge 1$ and
$D \ge 0$, let $\nu$ be a stochastic bandit whose $K^D$ arms are the leaves of the complete
$K$-ary tree of depth $D$, and let $B$ assign a real number $B_t(h, i)$ to each $t \ge 0$, each
history $h$ of $t$ rounds and each node $i$, measurably in $h$. Let $\pi$ be a bandit tree search
for $B$, and run it in the reward-stack model of $\nu$ for $n$ rounds: each leaf $j$ has a stack
of rewards $x_{j,1}, x_{j,2}, \dots$, all independent with law $\nu_j$, and the $s$-th visit of
leaf $j$ yields $x_{j,s}$. Then, for every round $t \in \{1, \dots, n\}$, almost surely the leaf
$I_t$ of round $t$ is reached by a trajectory from the root that moves from every node of depth
below $D$ to a child of largest bound after the first $t - 1$ rounds, the bound of a node being
$+\infty$ while none of these rounds passes through it.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF pp. 2
and 3)][coquelin2007tree], where each round runs a trajectory of Algorithm 1 in a binary tree and
the successive visits of a leaf yield independent rewards in $[0, 1]$ with the law of that leaf,
the leaf of each round being determined by the earlier rewards; the almost sure statement, in the
$K$-ary tree with reward laws on $\mathbb{R}$, is derived here. -/
theorem ae_isAllowedLeaf_rewardStackLaw {B : ∀ t, History (K ^ D) t → Node K D → ℝ}
    (hB : ∀ t i, Measurable fun h : History (K ^ D) t ↦ B t h i) {π : Policy (K ^ D)}
    (hπ : IsBanditTreeSearch B π) {n : ℕ} (t : Fin n) :
    ∀ᵐ p ∂rewardStackLaw ν π n,
      IsAllowedLeaf (treeBound B (Fin.take t t.isLt.le p.2)) (p.2 t).1 := by
  have hmeas : Measurable (fun p : (ℕ → Fin (K ^ D) → ℝ) × History (K ^ D) n ↦
      ((p.1, Fin.take t t.isLt.le p.2), (p.2 t).1)) :=
    (measurable_fst.prodMk ((History.measurable_take _ _).comp measurable_snd)).prodMk
      ((measurable_pi_apply t).comp measurable_snd).fst
  have hS : MeasurableSet {q : ((ℕ → Fin (K ^ D) → ℝ) × History (K ^ D) t) × Fin (K ^ D) |
      IsAllowedLeaf (treeBound B q.1.2) q.2} := by
    have : {q : ((ℕ → Fin (K ^ D) → ℝ) × History (K ^ D) t) × Fin (K ^ D) |
        IsAllowedLeaf (treeBound B q.1.2) q.2} =
        ⋃ j, (Prod.snd ⁻¹' {j}) ∩ ((fun q : ((ℕ → Fin (K ^ D) → ℝ) × History (K ^ D) t) ×
          Fin (K ^ D) ↦ q.1.2) ⁻¹' {h | IsAllowedLeaf (treeBound B h) j}) := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.iUnion fun j ↦ (measurable_snd (measurableSet_singleton j)).inter
      ((measurable_snd.comp measurable_fst) (measurableSet_isAllowedLeaf hB t j))
  have h1 : ∀ᵐ q ∂(rewardStackLaw ν π n).map
      (fun p ↦ ((p.1, Fin.take t t.isLt.le p.2), (p.2 t).1)),
      IsAllowedLeaf (treeBound B q.1.2) q.2 := by
    rw [map_take_action_rewardStackLaw, Measure.ae_compProd_iff hS]
    exact ae_of_all _ fun q ↦ by simpa [Kernel.prodMkLeft_apply] using hπ t q.2
  exact ae_of_ae_map hmeas.aemeasurable h1

/-! ### The pseudo-regret -/

/-- **Pseudo-regret.** Let $K \ge 1$ and $D \ge 0$, and let $\nu$ be a stochastic bandit whose
$K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$, leaf $j$ having the mean
$\mu_j$ (taken to be $0$ when its reward law has no finite first moment). For a history of $n$
rounds that plays the leaves $I_1, \dots, I_n$, the pseudo-regret is

$$\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t},$$

where $\mu^*$ is the root's value.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], for a binary tree with leaf rewards in $[0, 1]$; here the tree is
$K$-ary and the reward laws are any probability measures on $\mathbb{R}$. -/
noncomputable def pseudoRegret {n : ℕ} (h : History (K ^ D) n) : ℝ :=
  n * nodeValue ν root - ∑ t, ν.mean (h t).1

/-- **Pseudo-regret as a sum over the rounds.** Let $K \ge 1$ and $D \ge 0$, and let $\nu$ be a
stochastic bandit whose $K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$. For
every history of $n$ rounds that plays the leaves $I_1, \dots, I_n$,

$$\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t} = \sum_{t=1}^n \Delta_{I_t},$$

where $\mu_j$ is the mean of leaf $j$ (taken to be $0$ when its reward law has no finite first
moment), $\mu^*$ the root's value and $\Delta_j = \mu^* - \mu_j$ the gap of leaf $j$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], which defines the pseudo-regret and the gaps $\Delta_j$ for a
binary tree with leaf rewards in $[0, 1]$; the sum over the rounds, in the $K$-ary tree with
reward laws on $\mathbb{R}$, is derived here. -/
theorem pseudoRegret_eq_sum_nodeGap {n : ℕ} (h : History (K ^ D) n) :
    pseudoRegret ν h = ∑ t, nodeGap ν (leaf (h t).1) := by
  simp only [pseudoRegret, nodeGap, nodeValue_leaf, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Pseudo-regret through the leaf counts and gaps.** Let $K \ge 1$ and $D \ge 0$, and let
$\nu$ be a stochastic bandit whose $K^D$ arms are the leaves of the complete $K$-ary tree of depth
$D$. For every history of $n$ rounds that plays the leaves $I_1, \dots, I_n$,

$$\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t} = \sum_{j} n_j(n) \, \Delta_j,$$

the sum running over the leaves $j$, where $n_j(n)$ is the number of rounds that play the leaf
$j$, $\mu_j$ is the mean of leaf $j$ (taken to be $0$ when its reward law has no finite first
moment), $\mu^*$ the root's value and $\Delta_j = \mu^* - \mu_j$ the gap of leaf $j$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], which states this identity for a binary tree with leaf rewards in
$[0, 1]$; the form for the $K$-ary tree with reward laws on $\mathbb{R}$ is derived here. -/
theorem pseudoRegret_eq_sum_visitCount_mul_nodeGap {n : ℕ} (h : History (K ^ D) n) :
    pseudoRegret ν h = ∑ j, (visitCount (leaf j) h : ℝ) * nodeGap ν (leaf j) := by
  rw [pseudoRegret_eq_sum_nodeGap]
  simp only [visitCount_leaf]
  exact sum_comp_fst_eq_sum_pullCount_mul (fun j ↦ nodeGap ν (leaf j)) h

theorem pseudoRegret_nonneg {n : ℕ} (h : History (K ^ D) n) : 0 ≤ pseudoRegret ν h := by
  rw [pseudoRegret_eq_sum_nodeGap]
  exact sum_nonneg fun t _ ↦ nodeGap_nonneg ν _

/-- **Expected pseudo-regret.** Let $K \ge 1$ and $D \ge 0$, let $\nu$ be a stochastic bandit
whose $K^D$ arms are the leaves of the complete $K$-ary tree of depth $D$ and whose reward laws
have finite first moments, and let $\pi$ be any policy. In the reward-stack model of $\nu$ run with
$\pi$ for $n$ rounds, the expectation of the pseudo-regret
$\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t}$ is the regret
$n \mu^* - \mathbb{E}\big[\sum_{t=1}^n X_t\big]$, where $X_t$ is the reward of round $t$:
$\mathbb{E}[\bar R_n] = n \mu^* - \mathbb{E}\big[\sum_{t=1}^n X_t\big]$.

Source: [P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1,
PDF p. 3)][coquelin2007tree], which, for a binary tree with leaf rewards in $[0, 1]$, compares
the pseudo-regret with the regret measured against the rewards of an optimal leaf, a different
quantity; this identity with the expected reward of the policy, in the $K$-ary tree with reward
laws on $\mathbb{R}$ with finite means, is derived here. -/
theorem integral_pseudoRegret_eq_regret (π : Policy (K ^ D)) (hν : ν.HasFiniteMeans) (n : ℕ) :
    ∫ p, pseudoRegret ν p.2 ∂rewardStackLaw ν π n = regret ν π n := by
  have hmeas : Measurable fun h : History (K ^ D) n ↦ pseudoRegret ν h := by
    simp_rw [pseudoRegret_eq_sum_visitCount_mul_nodeGap, visitCount_leaf]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount j)).mul_const _
  rw [← integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable,
    map_snd_rewardStackLaw, regret_eq_sum_sub_mul_integral_pullCount ν π hν n]
  simp_rw [pseudoRegret_eq_sum_visitCount_mul_nodeGap, visitCount_leaf, nodeGap_leaf]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_pullCount _ j).mul_const _]
  simp_rw [integral_mul_const, mul_comm]

end Cslib.MachineLearning.Bandit.TreeSearch
