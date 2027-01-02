/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree
public import CSLibExt.Algorithms.Lean.DataStructures.PotentialMethod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Amortized analysis of splaying: the access lemma

Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985) 652–686, §2.

**Cost model.** The cost of `splay x t` is the number of rotations it performs, or one if it
performs none (Sleator–Tarjan, §2: "As a measure of the running time of a splaying operation,
we use the number of rotations done, unless there are no rotations, in which case we charge one
for the splaying"). A zig-zig or zig-zag step counts two rotations, a zig step one.

**Potential.** Each item `i` has a positive weight `w(i)`; the size of a node is the total
weight of its subtree (`weight`), its rank is `log₂` of that size, and the potential of a tree
is the sum of the ranks of its nodes (`potentialW`). With unit weights the size is the number of
nodes of the subtree (`potential`).

**Results.**
* `access_lemma_weighted`: for any positive weights, the amortized cost of splaying `t` at `x`
  is at most `3 (log₂ W(t) - log₂ W(focus x t)) + 1`, Lemma 1 (Access Lemma) of Sleator–Tarjan;
  for a present key of a search tree, at most `3 (log₂ W(t) - log₂ w(x)) + 1`
  (`amortized_cost_le_weighted`);
* `access_sequence_le_weighted`: the total cost of a sequence of accesses is at most
  `∑_j (3 log₂ (W / w(x_j)) + 1) + ∑_i log₂ (W / w(i))`, from which Sleator and Tarjan derive
  their Theorems 1–3 by choosing weights; `static_optimality` is Theorem 2 (Static Optimality);
* `access_lemma`: with unit weights, the amortized cost of splaying `t` at `x` is at most
  `3 (log₂ |t| - log₂ |focus x t|) + 1`, where `focus x t` is the subtree rooted at the last
  node of the search path for `x` (the node containing `x` when `x` is present). This is
  Lemma 1 (Access Lemma) of Sleator–Tarjan with unit weights.
* `amortized_cost_le`: hence the amortized cost of one splay on an `n`-node tree is at most
  `3 log₂ n + 1`.
* `balance_theorem`: any `m` successive splays starting from an `n`-node tree cost in total
  at most `m (3 log₂ n + 1) + n log₂ n`, the explicit form of Theorem 1 (Balance Theorem).
* `amortized_splayMax_le`: the amortized cost of `splayMax t` on an `n`-node
  search tree is at most `3 log₂ n + 1` in the repo's rotation-based cost
  model (the FDSA/AFP `A_splay_max` analogue; AFP states `3 * φ t + 1`
  with `φ t = log₂ (size1 t)`).
* `amortized_delete_le`: the amortized cost of `delete x t` on an `n`-node
  search tree is at most `5 log₂ n + 2` in the repo's rotation-based cost
  model (the FDSA/AFP `A_delete` analogue; AFP states `6 log₂ (size1 t) + 2`).
* `amortized_nipkowInsert_le`: the amortized cost of the book's `nipkowInsert x t`
  is at most `4 log₂ n + 2` in the repo's rotation-based cost model (the FDSA/AFP
  `A_insert` analogue; AFP states `4 log₂ (size1 t) + 2`). The tree is the same as
  `insert x t` (`insert_eq_nipkowInsert`); `costInsert` charges the book's
  splay-then-rebuild, not the `split` that `insert` performs instead.

**On the splaying variant.** `SplayTree.splay` is recursive and consumes two levels of the
search path per step starting from the root, so when the access depth is odd its single
rotation (zig) happens at the bottom of the path rather than at the root as in Sleator and
Tarjan's bottom-up splaying; the resulting tree can differ. The access-lemma argument applies
verbatim, since the bound for a zig step, `1 + 3 (r'(x) - r(x))`, holds wherever the step
occurs; `access_lemma_weighted` (hence `access_lemma`) proves this for the recursive
formulation.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace SplayTree

variable {α : Type u}

/-- **Splay-tree potential.**
For a binary tree $t$, write $|u|$ for the number of nodes of a subtree $u$. The potential of $t$
is

$$\Phi(t) = \sum_{x \in t} \log_2 |t_x|,$$

the sum over the nodes $x$ of $t$ of the rank $\log_2 |t_x|$ of the subtree $t_x$ rooted at
$x$. This is Sleator and Tarjan's potential with every item of weight one, so that the size
$s(x)$ of a node is the number of nodes below it.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2 (sizes, ranks and potential; binary logarithms throughout). -/
noncomputable def potential : BinaryTree α → ℝ
  | .nil => 0
  | .node k l r =>
      potential l + potential r + Real.logb 2 ((BinaryTree.node k l r).numNodes : ℝ)

/-- **Number of rotations performed by splaying.**
Over a linear order, the number of rotations performed by the splay operation at a key $x$ on a
binary tree is defined recursively. It is $0$ for the empty tree. For a node with key $k$, left
subtree $l$ and right subtree $r$:

- if $x = k$, it is $0$;
- if $x < k$: it is $0$ if $l$ is empty; otherwise, with $l$ having key $k'$ and subtrees $l'$
  (left) and $r'$ (right), it is $1$ if $x = k'$; if $x < k'$ it is $1$ when $l'$ is empty and
  two plus the number of rotations for $x$ on $l'$ otherwise; if $x > k'$ it is $1$ when $r'$ is
  empty and two plus the number of rotations for $x$ on $r'$ otherwise;
- if $x > k$: symmetrically, it is $0$ if $r$ is empty; otherwise, with $r$ having key $k'$ and
  subtrees $l'$ and $r'$, it is $1$ if $x = k'$; if $x > k'$ it is $1$ when $r'$ is empty and two
  plus the number of rotations for $x$ on $r'$ otherwise; if $x < k'$ it is $1$ when $l'$ is empty
  and two plus the number of rotations for $x$ on $l'$ otherwise.

A zig step counts one rotation and a zig-zig or zig-zag step counts two.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2 (zig, zig-zig and zig-zag steps). -/
def rotations [LinearOrder α] (x : α) : BinaryTree α → ℕ
  | .nil => 0
  | .node k l r =>
      if x = k then 0
      else if x < k then
        match l with
        | .nil => 0
        | .node lk ll lr =>
            if x = lk then 1
            else if x < lk then
              match ll with
              | .nil => 1
              | .node _ _ _ => rotations x ll + 2
            else
              match lr with
              | .nil => 1
              | .node _ _ _ => rotations x lr + 2
      else
        match r with
        | .nil => 0
        | .node rk rl rr =>
            if x = rk then 1
            else if rk < x then
              match rr with
              | .nil => 1
              | .node _ _ _ => rotations x rr + 2
            else
              match rl with
              | .nil => 1
              | .node _ _ _ => rotations x rl + 2

/-- **Cost of a splay.** The number of rotations performed by `SplayTree.splay x t`, or one if
there are none (Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985),
§2). -/
def cost [LinearOrder α] (x : α) (t : BinaryTree α) : ℕ :=
  max 1 (rotations x t)

/-- **Subtree at the end of the search path.**
Over a linear order, the focus of a key $x$ in a binary tree is defined recursively. The empty
tree has empty focus. For a node with key $k$, left subtree $l$ and right subtree $r$: if $x = k$,
the focus is the node itself; if $x < k$, it is the node itself when $l$ is empty and the focus
of $x$ in $l$ otherwise; if $x > k$, it is the node itself when $r$ is empty and the focus of $x$
in $r$ otherwise.

So the focus is the subtree rooted at the last node visited by the binary-search descent for $x$:
the node holding $x$ if the descent finds it, and otherwise the node at which the descent would
leave the tree through an empty child. -/
def focus [LinearOrder α] (x : α) : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node k l r =>
      if x = k then .node k l r
      else if x < k then
        match l with
        | .nil => .node k l r
        | .node _ _ _ => focus x l
      else
        match r with
        | .nil => .node k l r
        | .node _ _ _ => focus x r

section Arithmetic

private theorem lg_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

private theorem lg_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast h)

end Arithmetic

/-- **Weight of a binary tree.**
For a real weight function $w$ on keys, the weight $W(t)$ of a binary tree $t$ is the sum, over the
nodes of $t$, of $w(k)$ for the key $k$ of the node. With positive weights, the weight of the
subtree rooted at a node $x$ is Sleator and Tarjan's size $s(x)$.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2 (item weights and node sizes). -/
def weight (w : α → ℝ) : BinaryTree α → ℝ
  | .nil => 0
  | .node k l r => weight w l + w k + weight w r

/-- **Weighted splay-tree potential.**
For real item weights $w$, the potential of a binary tree $t$ is

$$\Phi_w(t) = \sum_{x \in t} \log_2 W(t_x),$$

the sum over the nodes $x$ of the rank $r(x) = \log_2 s(x)$, where $s(x) = W(t_x)$ is the weight of
the subtree rooted at $x$. Here $\log_2 y$ stands for $\log_2 |y|$ when $y \ne 0$, and $\log_2 0 =
0$; for positive weights every subtree weight is positive and these conventions are not needed.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2 (sizes, ranks and potential). -/
noncomputable def potentialW (w : α → ℝ) : BinaryTree α → ℝ
  | .nil => 0
  | .node k l r => potentialW w l + potentialW w r + Real.logb 2 (weight w (.node k l r))

theorem weight_nonneg {w : α → ℝ} (hw : ∀ a, 0 < w a) : ∀ t : BinaryTree α, 0 ≤ weight w t
  | .nil => le_rfl
  | .node k l r => by
      have := weight_nonneg hw l
      have := weight_nonneg hw r
      have := hw k
      simp only [weight]
      linarith

theorem weight_node_pos {w : α → ℝ} (hw : ∀ a, 0 < w a) (k : α) (l r : BinaryTree α) :
    0 < weight w (.node k l r) := by
  have := weight_nonneg hw l
  have := weight_nonneg hw r
  have := hw k
  simp only [weight]
  linarith

theorem weight_eq_sum_inorder (w : α → ℝ) : ∀ t : BinaryTree α,
    weight w t = ((BinarySearchTree.inorder t).map w).sum
  | .nil => by simp [weight, BinarySearchTree.inorder, BinarySearchTree.inorderAux]
  | .node k l r => by
      rw [weight, weight_eq_sum_inorder w l, weight_eq_sum_inorder w r,
        BinarySearchTree.inorder_node]
      simp [List.sum_cons]
      ring

/-- **Splaying preserves the weight of a tree.**
For every weight function $w$, key $x$ and binary tree $t$, the splayed tree $S_x(t)$ has the same
weight as $t$: $W(S_x(t)) = W(t)$. Splaying preserves the inorder sequence of keys, and the weight
is the sum of $w$ over that sequence. -/
theorem weight_splay [LinearOrder α] (w : α → ℝ) (x : α) (t : BinaryTree α) :
    weight w (splay x t) = weight w t := by
  rw [weight_eq_sum_inorder, weight_eq_sum_inorder, inorder_splay]

private theorem lgR_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    Real.logb 2 a ≤ Real.logb 2 b :=
  Real.logb_le_logb_of_le (by norm_num) ha h

private theorem lgR_add_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ c) :
    Real.logb 2 a + Real.logb 2 b ≤ 2 * Real.logb 2 c - 2 := by
  have hc : 0 < c := by linarith
  have hab : a * b ≤ c ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  have hlog : Real.logb 2 (a * b) ≤ Real.logb 2 (c ^ 2 / 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hab
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul ha.ne' hb.ne', Real.logb_div (by positivity) (by norm_num),
    Real.logb_pow, h4] at hlog
  push_cast at hlog
  linarith

local grind_pattern lgR_mono => Real.logb 2 a, Real.logb 2 b

private theorem focus_left [LinearOrder α] {x k : α} {l : BinaryTree α} (r : BinaryTree α)
    (hl : l ≠ .nil) (hk : x < k) : focus x (.node k l r) = focus x l := by
  cases l <;> simp_all [focus, hk.ne]

private theorem focus_right [LinearOrder α] {x k : α} (l : BinaryTree α) {r : BinaryTree α}
    (hr : r ≠ .nil) (hxk : x ≠ k) (hk : ¬x < k) : focus x (.node k l r) = focus x r := by
  cases r <;> simp_all [focus]

/-- **Access lemma for splay trees.** For every assignment of positive weights `w` to the keys,
every binary tree `t` and every key `x`, the amortized cost of splaying `t` at `x`, namely its
cost (rotations, or one if none) plus the change in the weighted potential, is at most
`3 (log₂ W(t) - log₂ W(focus x t)) + 1`, where `W` is the total weight of a subtree and
`focus x t` is the subtree rooted at the node that splaying brings to the root (Sleator and
Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985), Lemma 1 (Access Lemma)).
No search-tree ordering is needed. -/
theorem access_lemma_weighted [LinearOrder α] {w : α → ℝ} (hw : ∀ a, 0 < w a) (x : α)
    (t : BinaryTree α) :
    (cost x t : ℝ) + potentialW w (splay x t) - potentialW w t ≤
      3 * (Real.logb 2 (weight w t) - Real.logb 2 (weight w (focus x t))) + 1 := by
  have hW := weight_nonneg hw
  have hlt : ∀ k, k < x → ¬x < k := fun _ => lt_asymm
  have hgt : ∀ k, ¬x = k → ¬k < x → x < k := fun _ hne h => lt_of_le_of_ne (not_lt.mp h) hne
  fun_induction splay x t
  -- no rotation
  case case1 | case2 | case3 | case9 => rw [cost, rotations.eq_def]; simp [focus, *]
  -- a zig, on the node holding `x` or at the end of the search path
  case case4 | case5 h _ | case7 h _ | case10 | case11 h _ | case13 h _ =>
    try obtain rfl := splay_eq_nil.mp h
    rw [cost, rotations.eq_def]
    simp [focus, potentialW, weight, *]
    grind
  -- a zig-zig or a zig-zag above the splayed subtree `s`: two of the ranks add up to at most
  -- `2 log₂ W(t) - 2`
  case' case6 k r _ _ a s b _ _ d c c' h ih =>
    have hlog := @lgR_add_le (weight w s) (weight w (.node k b r))
      (weight w (.node k (.node a s b) r))
  case' case8 k r _ _ a b s _ _ d c c' h ih =>
    have hlog := @lgR_add_le (weight w (.node a b c)) (weight w (.node k c' r))
      (weight w (.node k (.node a b s) r))
  case' case12 k l _ _ a b s _ _ d c c' h ih =>
    have hlog := @lgR_add_le (weight w s) (weight w (.node k l b))
      (weight w (.node k l (.node a b s)))
  case' case14 k l _ _ a s b _ _ d c c' h ih =>
    have hlog := @lgR_add_le (weight w (.node k l c)) (weight w (.node a c' b))
      (weight w (.node k l (.node a s b)))
  all_goals
    have hs := congrArg (weight w) h
    have hc : (rotations x s : ℝ) ≤ cost x s := mod_cast le_max_right _ _
    rw [weight_splay] at hs
    rw [h] at ih
    cases s with
    | nil => cases h
    | node e u v =>
      rw [cost, rotations.eq_def]
      simp only [potentialW, weight] at ih hs hlog ⊢
      simp [focus_left, focus_right, *]
      grind

/-- **Unit weights give the number of nodes.**
With every weight equal to one, the weight of a binary tree is its number of nodes: $W(t) = |t|$. -/
theorem weight_one : ∀ t : BinaryTree α, weight (fun _ => (1 : ℝ)) t = t.numNodes
  | .nil => by simp [weight]
  | .node k l r => by
      rw [weight, weight_one l, weight_one r]
      push_cast [BinaryTree.numNodes]
      ring

/-- **Unit-weight potential is the splay-tree potential.** With every weight equal to one, the
weighted potential `potentialW` of a binary tree equals its unit-weight potential `potential`. -/
theorem potential_eq_potentialW_one : ∀ t : BinaryTree α,
    potential t = potentialW (fun _ => (1 : ℝ)) t
  | .nil => rfl
  | .node k l r => by
      rw [potential, potentialW, potential_eq_potentialW_one l, potential_eq_potentialW_one r,
        weight_one]

/-- **Access lemma for splay trees (unit weights).** For every binary tree `t` and key `x`, the
amortized cost of splaying `t` at `x`, namely its cost (rotations, or one if none) plus the
change in the sum-of-logs potential, is at most `3 (log₂ |t| - log₂ |focus x t|) + 1`, where
`|·|` is the number of nodes and `focus x t` is the subtree rooted at the node that splaying
brings to the root (Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3)
(1985), Lemma 1 (Access Lemma), with all weights equal to one). No search-tree ordering is
needed. -/
theorem access_lemma [LinearOrder α] (x : α) (t : BinaryTree α) :
    (cost x t : ℝ) + potential (splay x t) - potential t ≤
      3 * (Real.logb 2 (t.numNodes : ℝ) - Real.logb 2 ((focus x t).numNodes : ℝ)) + 1 := by
  have h := access_lemma_weighted (w := fun _ : α => (1 : ℝ)) (fun _ => one_pos) x t
  rwa [← potential_eq_potentialW_one, ← potential_eq_potentialW_one, weight_one,
    weight_one] at h

/-- **Amortized cost of a splay is at most `3 log₂ n + 1`.** On a tree with `n` nodes, the
cost of `splay x t` plus the change in potential is at most `3 log₂ n + 1` (Sleator and
Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985), Lemma 1 with unit weights,
as used in the proof of Theorem 1). -/
theorem amortized_cost_le [LinearOrder α] (x : α) (t : BinaryTree α) :
    (cost x t : ℝ) + potential (splay x t) - potential t ≤
      3 * Real.logb 2 (t.numNodes : ℝ) + 1 := by
  have h := access_lemma x t
  have := lg_nonneg (focus x t).numNodes
  linarith

/-- **The splay-tree potential is nonnegative.**
For every binary tree $t$, $\Phi(t) \ge 0$: each term of the potential is $\log_2$ of a subtree
size, which is at least one. -/
theorem potential_nonneg : ∀ t : BinaryTree α, 0 ≤ potential t
  | .nil => le_rfl
  | .node k l r => by
      have := potential_nonneg l
      have := potential_nonneg r
      have := lg_nonneg (BinaryTree.node k l r).numNodes
      simp only [potential]
      linarith

theorem potentialW_le_card_mul {w : α → ℝ} (hw : ∀ a, 0 < w a) : ∀ t : BinaryTree α,
    potentialW w t ≤ (t.numNodes : ℝ) * Real.logb 2 (weight w t)
  | .nil => by simp [potentialW]
  | .node k l r => by
      have hl := potentialW_le_card_mul hw l
      have hr := potentialW_le_card_mul hw r
      have hle : ∀ s : BinaryTree α, weight w s ≤ weight w (.node k l r) →
          (s.numNodes : ℝ) * Real.logb 2 (weight w s) ≤
            s.numNodes * Real.logb 2 (weight w (.node k l r)) := by
        intro s hs
        cases s with
        | nil => simp
        | node a b c =>
            exact mul_le_mul_of_nonneg_left (lgR_mono (weight_node_pos hw a b c) hs)
              (by positivity)
      have hlT := hle l (by simp only [weight]; linarith [weight_nonneg hw r, hw k])
      have hrT := hle r (by simp only [weight]; linarith [weight_nonneg hw l, hw k])
      rw [potentialW]
      push_cast [BinaryTree.numNodes]
      nlinarith

/-- **Upper bound on the splay-tree potential.**
A binary tree with $n$ nodes has potential at most $n \log_2 n$ (which is $0$ for $n = 0$): each of
its $n$ subtrees has at most $n$ nodes.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2, the remark before Theorem 1 (net decrease in potential at most $\sum_i \log_2(W/w(i))$,
which is $n \log_2 n$ for unit weights). -/
theorem potential_le : ∀ t : BinaryTree α,
    potential t ≤ (t.numNodes : ℝ) * Real.logb 2 (t.numNodes : ℝ) := fun t => by
  simpa only [potential_eq_potentialW_one, weight_one] using
    potentialW_le_card_mul (fun _ : α => one_pos) t

/-- **Trees of a run of splays.**
Over a linear order, for a sequence of keys $x_0, x_1, \dots$ and a binary tree $t$, the trees
$t_0, t_1, \dots$ of the run of splays are defined by $t_0 = t$ and $t_{i+1} = S_{x_i}(t_i)$, the
result of splaying $t_i$ at $x_i$. So $t_i$ is obtained from $t$ by splaying successively at
$x_0, \dots, x_{i-1}$. -/
def splayRun [LinearOrder α] (xs : ℕ → α) (t : BinaryTree α) : ℕ → BinaryTree α
  | 0 => t
  | i + 1 => splay (xs i) (splayRun xs t i)

/-- **Splaying preserves the number of nodes along a run.**
Over a linear order, for every sequence of keys $x_0, x_1, \dots$, every binary tree $t$ and every
$i \in \mathbb{N}$, the tree obtained from $t$ by splaying successively at $x_0, \dots, x_{i-1}$
has as many nodes as $t$. -/
theorem numNodes_splayRun [LinearOrder α] (xs : ℕ → α) (t : BinaryTree α) :
    ∀ i, (splayRun xs t i).numNodes = t.numNodes
  | 0 => rfl
  | i + 1 => by rw [splayRun, numNodes_splay, numNodes_splayRun xs t i]

/-- **Balance theorem for splay trees.** Starting from any binary tree with `n` nodes, `m`
successive splays cost in total at most `m (3 log₂ n + 1) + n log₂ n`, where the cost of a
splay is its number of rotations, or one if it performs none. This is the explicit form of
Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985), Theorem 1
(Balance Theorem), "the total access time is `O((m + n) log n + m)`", obtained, as in their
proof, from the access lemma and the potential method. -/
theorem balance_theorem [LinearOrder α] (xs : ℕ → α) (t : BinaryTree α) (m : ℕ) :
    (∑ i ∈ Finset.range m, (cost (xs i) (splayRun xs t i) : ℝ)) ≤
      m * (3 * Real.logb 2 (t.numNodes : ℝ) + 1) +
        t.numNodes * Real.logb 2 (t.numNodes : ℝ) := by
  have key := PotentialMethod.sum_cost_le_of_amortizedCost_le potential (splayRun xs t)
    (fun i => (cost (xs i) (splayRun xs t i) : ℝ))
    (fun _ => 3 * Real.logb 2 (t.numNodes : ℝ) + 1) m (by
      intro i _
      have h := amortized_cost_le (xs i) (splayRun xs t i)
      rw [numNodes_splayRun] at h
      simpa [PotentialMethod.amortizedCost, splayRun] using h)
  have h0 : potential (splayRun xs t 0) ≤ t.numNodes * Real.logb 2 (t.numNodes : ℝ) :=
    potential_le t
  have hm := potential_nonneg (splayRun xs t m)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
  linarith

/-- **Number of rotations performed by `splayMax`.** `rotationsMax t` counts the single
rotations performed by `SplayTree.splayMax t`: one for a zig step and two for a
zig-zig step, mirroring the recursion of `splayMax` (Sleator and Tarjan, §2, for the
maximum). No ordering is needed. -/
def rotationsMax : BinaryTree α → ℕ
  | .nil => 0
  | .node _ _ .nil => 0
  | .node _ _ (.node _ _ rr) =>
      match splayMax rr with
      | .nil => 1
      | .node _ _ _ => rotationsMax rr + 2

/-- **Cost of `splayMax`.** The number of rotations performed by `SplayTree.splayMax t`,
or one if there are none, following the cost model of `cost` (Sleator and Tarjan, §2). -/
def costMax (t : BinaryTree α) : ℕ :=
  max 1 (rotationsMax t)

/-- **Cost of `delete`.** The cost of `SplayTree.delete x t`: the cost of the splay,
plus the cost of `splayMax` on the left subtree when `x` is found (Nipkow, FDSA §21.1). -/
def costDelete [LinearOrder α] (x : α) (t : BinaryTree α) : ℕ :=
  match splay x t with
  | .nil => 1
  | .node a l _r => if x = a then cost x t + costMax l else cost x t

/-- **Cost of the book's insert.** The cost of `SplayTree.nipkowInsert x t`: the cost
of the splay; the rebuilding of the tree around the new root is free, as in Nipkow's
time function `Tinsert = Tsplay` (FDSA Appendix B.9). It charges the book's
splay-then-rebuild: `SplayTree.insert x t` is the same tree (`insert_eq_nipkowInsert`),
but the `split` that `SplayTree.insert` performs instead of the rebuild is not charged.
Exception: on the empty tree this cost is `1` (a splay with no rotations still costs
one), whereas the reference's time function `Tinsert` is `0` there. On nonempty
input, both models charge only the splay, but count it differently: this model counts
individual rotations (with a minimum of one), whereas the reference counts
time-function steps. -/
def costInsert [LinearOrder α] (x : α) (t : BinaryTree α) : ℕ :=
  cost x t

private theorem costDelete_eq_of_nil [LinearOrder α] {x : α} {t : BinaryTree α}
    (hsp : splay x t = .nil) : costDelete x t = 1 := by
  unfold costDelete
  rw [hsp]

private theorem costDelete_eq_of_ne [LinearOrder α] {x a : α} {t l r : BinaryTree α}
    (hsp : splay x t = .node a l r) (hxa : x ≠ a) : costDelete x t = cost x t := by
  unfold costDelete
  rw [hsp]
  simp [hxa]

private theorem costDelete_eq_of_eq [LinearOrder α] {x a : α} {t l r : BinaryTree α}
    (hsp : splay x t = .node a l r) (hxa : x = a) :
    costDelete x t = cost x t + costMax l := by
  unfold costDelete
  rw [hsp]
  simp [hxa]

/-- **Logarithm monotonicity, including zero.** `log₂ m ≤ log₂ n` for `m ≤ n`, with
`log₂ 0 = 0`. -/
private theorem logb_mono_zero {m n : ℕ} (h : m ≤ n) :
    Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.logb_zero]
    exact lg_nonneg n
  · exact lg_mono h0 h

/-- **`log₂ (n + 1) ≤ log₂ n + 1` for `n ≥ 1`.** Since `n + 1 ≤ 2n`. -/
private theorem logb_succ_le {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (n : ℝ) + 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (((n + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
    push_cast
    linarith
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast Nat.succ_pos n) hle
  have h2 : Real.logb 2 (2 * (n : ℝ)) = Real.logb 2 (n : ℝ) + 1 := by
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnpos),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  linarith

/-- **Potential of a splay with known root.** If `splay x t` has root `a` with
subtrees `l` and `r`, its potential is `potential l + potential r + log₂ |t|`. -/
private theorem potential_splay_eq_of_eq [LinearOrder α] {x a : α} {t l r : BinaryTree α}
    (hs : splay x t = .node a l r) :
    potential (splay x t) = potential l + potential r + Real.logb 2 (t.numNodes : ℝ) := by
  have hnum : (BinaryTree.node a l r).numNodes = t.numNodes := by
    rw [← hs]
    exact numNodes_splay
  rw [hs]
  simp only [potential, hnum]

/-- **Potential of a `splayMax` with known root.** If `splayMax t` has root `m` with
subtrees `l'` and `D`, its potential is `potential l' + potential D + log₂ |t|`. -/
private theorem potential_splayMax_eq_of_eq_node {m : α} {t l' D : BinaryTree α}
    (hmax : splayMax t = .node m l' D) :
    potential (splayMax t) = potential l' + potential D + Real.logb 2 (t.numNodes : ℝ) := by
  have hnum : (BinaryTree.node m l' D).numNodes = t.numNodes := by
    rw [← hmax]
    exact numNodes_splayMax
  rw [hmax]
  simp only [potential, hnum]

/-- **Potential of a deletion with known shape.** If `splay x t` has root `x` with
subtrees `l` and `r`, and `splayMax l` has root `m` with left subtree `l'`, the
deleted tree has potential `potential l' + potential r + log₂ (|t| - 1)`. -/
private theorem potential_delete_eq_of_eq_node [LinearOrder α] {x a m : α}
    {t l r l' D : BinaryTree α} (hsp : splay x t = .node a l r) (hxa : x = a)
    (hmax : splayMax l = .node m l' D) :
    potential (delete x t) =
      potential l' + potential r + Real.logb 2 (((t.numNodes - 1 : ℕ) : ℝ)) := by
  obtain ⟨-, hin⟩ := splayMax_eq_node hmax
  have hlen : l'.numNodes + 1 = l.numNodes := by
    have h1 := congrArg List.length hin
    rw [List.length_append, List.length_singleton] at h1
    rw [← BinarySearchTree.numNodes_eq_length_inorder,
      ← BinarySearchTree.numNodes_eq_length_inorder] at h1
    exact h1
  have ht : t.numNodes = l.numNodes + r.numNodes + 1 := by
    have h1 : (BinaryTree.node a l r).numNodes = t.numNodes := by
      rw [← hsp]
      exact numNodes_splay
    simp only [BinaryTree.numNodes] at h1
    omega
  have hnum : (BinaryTree.node m l' r).numNodes = t.numNodes - 1 := by
    simp only [BinaryTree.numNodes]
    omega
  rw [delete_eq_of_eq_node hsp hxa hmax]
  simp only [potential, hnum]

/-- **Splaying for the rightmost key costs as many rotations as splaying for an upper bound.**
For a search tree `t` and a key `a` at least every key of
`t`, splaying for the rightmost key costs as many rotations as splaying for `a`. -/
public theorem rotationsMax_eq_rotations [LinearOrder α] {t : BinaryTree α}
    (hOrd : BinarySearchTree.Ordered t) {a : α} (ha : ∀ y ∈ t, y ≤ a) :
    rotationsMax t = rotations a t := by
  -- the search for `a` always turns right, so the two recursions take the same steps
  fun_induction rotationsMax t with
  | case1 => rfl
  | case2 k l =>
      rw [rotations.eq_def]
      rcases (ha k (by simp)).eq_or_lt with rfl | hka
      · simp
      · simp [hka.ne', hka.not_gt]
  | case3 k l b c s h =>
      obtain rfl := splayMax_eq_nil.mp h
      obtain ⟨-, -, -, -, hkb, -⟩ := hOrd
      rw [rotations.eq_def]
      rcases (ha b (by simp)).eq_or_lt with rfl | hba
      · simp [hkb.ne', hkb.not_gt]
      · simp [(hkb.trans hba).ne', (hkb.trans hba).not_gt, hba.ne', hba]
  | case4 k l b c s _ _ _ h ih =>
      cases s with
      | nil => cases h
      | node d u v =>
          obtain ⟨-, ⟨-, hs, -, -, hbd, -⟩, -, -, hkb, -⟩ := hOrd
          have hba := hbd.trans_le (ha d (by simp))
          have hka := hkb.trans hba
          rw [ih hs fun y hy => ha y (.inr (.inr (.inr (.inr hy)))),
            rotations.eq_def a (.node k _ _)]
          simp [hka.ne', hka.not_gt, hba.ne', hba]

/-- **Amortized cost of `splayMax` is at most `3 log₂ n + 1`.** Splaying the maximum
to the root costs, in the amortized sense, at most `3 log₂ n + 1` on an `n`-node
search tree in this file's rotation-based cost model (rotations, or 1 if none;
`potential` sums `log₂` of subtree sizes): `splayMax t` is `splay a t` for the
maximum key `a`, and the access lemma applies. This is the repo's analogue of the
FDSA/AFP `A_splay_max` bound, not FDSA's statement: AFP's `A_splay_max_ub3`
states `3 * φ t + 1`, with `φ t = log₂ (size1 t)`. -/
public theorem amortized_splayMax_le [LinearOrder α] (t : BinaryTree α)
    (hOrd : BinarySearchTree.Ordered t) :
    (costMax t : ℝ) + potential (splayMax t) - potential t ≤
      3 * Real.logb 2 (t.numNodes : ℝ) + 1 := by
  cases t with
  | nil => simp [costMax, rotationsMax, splayMax_nil, potential, Real.logb_zero]
  | node k l r =>
      obtain ⟨a, -, ha, hEq⟩ := exists_max_splay hOrd (by simp)
      have hcost : costMax (.node k l r) = cost a (.node k l r) := by
        simp only [costMax, cost, rotationsMax_eq_rotations hOrd ha]
      rw [hEq, hcost]
      have h := access_lemma a (.node k l r)
      have hlog := lg_nonneg ((focus a (.node k l r)).numNodes)
      linarith

/-- **Amortized cost of `delete` is at most `5 log₂ n + 2`.** Deleting from an `n`-node
search tree costs, in the amortized sense, at most `5 log₂ n + 2` in this file's
rotation-based cost model (rotations, or 1 if none; `potential` sums `log₂` of
subtree sizes). In the main case (after the splay the key is at the root and its
left subtree `l` is nonempty), the splay contributes at most `3 log₂ n + 1` (access
lemma) and the `splayMax` on `l` at most `3 log₂ |l| + 1`; replacing the root by the
maximum of `l` then changes the potential by `log₂ (n - 1) - log₂ n - log₂ |l|`,
which is at most `-log₂ |l|`. The total is therefore at most
`3 log₂ n + 2 log₂ |l| + 2 ≤ 5 log₂ n + 2`. This is the repo's analogue of the
FDSA/AFP `A_delete` bound, not FDSA's statement: AFP's `amor_delete` proves
`6 * log 2 (size1 t) + 2` in AFP's own time-function and potential model. -/
public theorem amortized_delete_le [LinearOrder α] (x : α) (t : BinaryTree α)
    (hOrd : BinarySearchTree.Ordered t) :
    (costDelete x t : ℝ) + potential (delete x t) - potential t ≤
      5 * Real.logb 2 (t.numNodes : ℝ) + 2 := by
  cases hs : splay x t with
  | nil =>
      have ht : t = .nil := splay_eq_nil.mp hs
      subst ht
      have hc : costDelete x (.nil : BinaryTree α) = 1 := costDelete_eq_of_nil hs
      have hd : delete x (.nil : BinaryTree α) = .nil := by simp [delete, hs]
      rw [hc, hd]
      simp only [potential, BinaryTree.numNodes, Nat.cast_zero, Real.logb_zero]
      norm_num
  | node a l r =>
      by_cases hxa : x = a
      · cases hmax : splayMax l with
        | nil =>
            have hl : l = .nil := splayMax_eq_nil.mp hmax
            subst hl
            rw [delete_eq_of_eq_nil hs hxa hmax, costDelete_eq_of_eq hs hxa]
            have hcostMax : costMax (.nil : BinaryTree α) = 1 := by
              simp [costMax, rotationsMax]
            rw [hcostMax]
            push_cast
            have hps := potential_splay_eq_of_eq hs
            simp only [potential] at hps
            have h1 := amortized_cost_le x t
            have hlog := lg_nonneg t.numNodes
            linarith
        | node m l' D =>
            have hps := potential_splay_eq_of_eq hs
            obtain ⟨hD, -⟩ := splayMax_eq_node hmax
            subst hD
            have hpm := potential_splayMax_eq_of_eq_node hmax
            simp only [potential] at hpm
            have hpd := potential_delete_eq_of_eq_node hs hxa hmax
            have hsOrd : BinarySearchTree.Ordered (.node a l r) := by
              rw [← hs]
              exact ordered_splay (x := x) hOrd
            obtain ⟨hOrdL, -, -, -⟩ := hsOrd
            have h1 := amortized_cost_le x t
            have h2 := amortized_splayMax_le l hOrdL
            rw [costDelete_eq_of_eq hs hxa]
            push_cast
            have hlog1 : Real.logb 2 (((t.numNodes - 1 : ℕ) : ℝ)) ≤
                Real.logb 2 (t.numNodes : ℝ) :=
              logb_mono_zero (Nat.sub_le _ _)
            have hlog2 : Real.logb 2 (l.numNodes : ℝ) ≤
                Real.logb 2 (t.numNodes : ℝ) := by
              apply logb_mono_zero
              have hnum : (BinaryTree.node a l r).numNodes = t.numNodes := by
                rw [← hs]
                exact numNodes_splay
              simp only [BinaryTree.numNodes] at hnum
              omega
            have hlogL := lg_nonneg l.numNodes
            have hlogT := lg_nonneg t.numNodes
            linarith
      · rw [delete_eq_of_ne hs hxa, costDelete_eq_of_ne hs hxa]
        have h1 := amortized_cost_le x t
        rw [hs] at h1
        have hlog := lg_nonneg t.numNodes
        linarith

/-- **Amortized cost of the book's insert is at most `4 log₂ n + 2`.** Inserting into an
`n`-node tree costs, in the amortized sense, at most `4 log₂ n + 2` in this file's
rotation-based cost model (rotations, or 1 if none; `potential` sums `log₂` of
subtree sizes): the splay contributes at most `3 log₂ n + 1`, and the new root adds
at most `log₂ n + 1` of potential (the new subtree of the old root contributes at
most `log₂ n`, and the new tree is at most one node larger). No search-tree
ordering is needed. This is the repo's analogue of the FDSA/AFP `A_insert` bound,
not FDSA's statement: AFP's `amor_insert` proves `4 * log 2 (size1 t) + 2` in AFP's
own time-function and potential model. -/
public theorem amortized_nipkowInsert_le [LinearOrder α] (x : α) (t : BinaryTree α) :
    (costInsert x t : ℝ) + potential (nipkowInsert x t) - potential t ≤
      4 * Real.logb 2 (t.numNodes : ℝ) + 2 := by
  simp only [costInsert]
  cases hs : splay x t with
  | nil =>
      have ht : t = .nil := splay_eq_nil.mp hs
      subst ht
      rw [nipkowInsert_eq_of_nil hs]
      have hc : cost x (.nil : BinaryTree α) = 1 := by simp [cost, rotations]
      have hp : potential (.node x .nil .nil : BinaryTree α) = 0 := by
        simp [potential, BinaryTree.numNodes, Real.logb_one]
      rw [hc, hp]
      simp only [potential, BinaryTree.numNodes, Nat.cast_zero, Real.logb_zero]
      norm_num
  | node a l r =>
      have hps := potential_splay_eq_of_eq hs
      have h1 := amortized_cost_le x t
      have hnum : (BinaryTree.node a l r).numNodes = t.numNodes := by
        rw [← hs]
        exact numNodes_splay
      have ht : t.numNodes = l.numNodes + r.numNodes + 1 := by
        simp only [BinaryTree.numNodes] at hnum
        omega
      have hlogT := lg_nonneg t.numNodes
      have hlog : Real.logb 2 (((t.numNodes + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (t.numNodes : ℝ) + 1 :=
        logb_succ_le (by omega)
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · have hnumN : (BinaryTree.node x l (.node a .nil r)).numNodes = t.numNodes + 1 := by
          simp only [BinaryTree.numNodes]
          omega
        have hlog1 : Real.logb 2 ((BinaryTree.node a .nil r).numNodes : ℝ) ≤
            Real.logb 2 (t.numNodes : ℝ) := logb_mono_zero (by simp; omega)
        rw [nipkowInsert_eq_of_lt hs hxa]
        simp only [potential, hnumN, zero_add]
        linarith
      · rw [nipkowInsert_eq_of_eq hs hxa, ← hs]
        linarith
      · have hnumN : (BinaryTree.node x (.node a l .nil) r).numNodes = t.numNodes + 1 := by
          simp only [BinaryTree.numNodes]
          omega
        have hlog1 : Real.logb 2 ((BinaryTree.node a l .nil).numNodes : ℝ) ≤
            Real.logb 2 (t.numNodes : ℝ) := logb_mono_zero (by simp; omega)
        rw [nipkowInsert_eq_of_gt hs hxa]
        simp only [potential, hnumN, add_zero]
        linarith

section Weighted

variable [LinearOrder α]

/-- **In a search tree the search for a present key ends at its node.**
If $t$ is a binary search tree containing the key $x$, the subtree at the end of the search path
$\mathrm{focus}(x, t)$ is rooted at a node holding $x$. -/
theorem focus_eq_node_of_mem {x : α} :
    ∀ {t : BinaryTree α}, BinarySearchTree.Ordered t → x ∈ t → ∃ l r, focus x t = .node x l r
  | .nil, _, hx => False.elim hx
  | .node k l r, hord, hx => by
      obtain ⟨hl, hr, hlk, hkr⟩ := hord
      rw [BinarySearchTree.all_iff_forall_mem] at hlk hkr
      rcases BinarySearchTree.mem_node.mp hx with hxl | rfl | hxr
      · rw [focus_left r (by rintro rfl; exact hxl) (hlk x hxl)]
        exact focus_eq_node_of_mem hl hxl
      · exact ⟨l, r, by simp [focus]⟩
      · rw [focus_right l (by rintro rfl; exact hxr) (hkr x hxr).ne' (hkr x hxr).not_gt]
        exact focus_eq_node_of_mem hr hxr

/-- **Amortized cost of accessing a present key.** For positive weights and a search tree `t`
containing `x`, the amortized cost of splaying `t` at `x` is at most `3 (log₂ W(t) - log₂ w(x)) + 1`
(Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985), Lemma 1,
`3 (r(t) - r(x)) + 1 = O(log (s(t) / s(x)))`, with `s(x) ≥ w(x)`). -/
theorem amortized_cost_le_weighted {w : α → ℝ} (hw : ∀ a, 0 < w a) {x : α} {t : BinaryTree α}
    (hord : BinarySearchTree.Ordered t) (hx : x ∈ t) :
    (cost x t : ℝ) + potentialW w (splay x t) - potentialW w t ≤
      3 * (Real.logb 2 (weight w t) - Real.logb 2 (w x)) + 1 := by
  have h := access_lemma_weighted hw x t
  obtain ⟨l, r, hf⟩ := focus_eq_node_of_mem hord hx
  have hle : Real.logb 2 (w x) ≤ Real.logb 2 (weight w (focus x t)) := by
    rw [hf]
    apply lgR_mono (hw x)
    have := weight_nonneg hw l
    have := weight_nonneg hw r
    simp only [weight]
    linarith
  linarith

omit [LinearOrder α] in
theorem sum_logb_le_potentialW {w : α → ℝ} (hw : ∀ a, 0 < w a) : ∀ t : BinaryTree α,
    ((BinarySearchTree.inorder t).map (fun i => Real.logb 2 (w i))).sum ≤ potentialW w t
  | .nil => by simp [BinarySearchTree.inorder, BinarySearchTree.inorderAux, potentialW]
  | .node k l r => by
      have hl := sum_logb_le_potentialW hw l
      have hr := sum_logb_le_potentialW hw r
      have hk : Real.logb 2 (w k) ≤ Real.logb 2 (weight w (.node k l r)) := by
        apply lgR_mono (hw k)
        have := weight_nonneg hw l
        have := weight_nonneg hw r
        simp only [weight]
        linarith
      rw [BinarySearchTree.inorder_node, potentialW]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith

theorem inorder_splayRun (xs : ℕ → α) (t : BinaryTree α) :
    ∀ i, BinarySearchTree.inorder (splayRun xs t i) = BinarySearchTree.inorder t
  | 0 => rfl
  | i + 1 => by rw [splayRun, inorder_splay, inorder_splayRun xs t i]

theorem ordered_splayRun (xs : ℕ → α) {t : BinaryTree α} (h : BinarySearchTree.Ordered t) :
    ∀ i, BinarySearchTree.Ordered (splayRun xs t i)
  | 0 => h
  | i + 1 => ordered_splay (ordered_splayRun xs h i)

theorem weight_splayRun (w : α → ℝ) (xs : ℕ → α) (t : BinaryTree α) :
    ∀ i, weight w (splayRun xs t i) = weight w t
  | 0 => rfl
  | i + 1 => by rw [splayRun, weight_splay, weight_splayRun w xs t i]

/-- **Splay-tree access bound for arbitrary weights.** For positive item weights `w`, a search
tree `t` of total weight `W` and keys `x₀, …, x_{m-1}` of `t`, the total cost of splaying
successively at them is at most
`∑_j (3 log₂ (W / w(x_j)) + 1) + ∑_{i ∈ t} log₂ (W / w(i))`: each access has amortized cost at
most `3 log₂ (W / w(x_j)) + 1`, and the potential drops by at most `∑_i log₂ (W / w(i))` since
the subtree at the node holding `i` has weight between `w(i)` and `W` (Sleator and Tarjan,
*Self-adjusting binary search trees*, J. ACM 32(3) (1985), §2, the remark before Theorem 1;
Theorems 1–3 are its instances). -/
theorem access_sequence_le_weighted {w : α → ℝ} (hw : ∀ a, 0 < w a) (xs : ℕ → α)
    {t : BinaryTree α} (hord : BinarySearchTree.Ordered t) (m : ℕ)
    (hmem : ∀ j < m, xs j ∈ t) :
    (∑ j ∈ Finset.range m, (cost (xs j) (splayRun xs t j) : ℝ)) ≤
      ∑ j ∈ Finset.range m, (3 * (Real.logb 2 (weight w t) - Real.logb 2 (w (xs j))) + 1) +
        ((BinarySearchTree.inorder t).map
          (fun i => Real.logb 2 (weight w t) - Real.logb 2 (w i))).sum := by
  have key := PotentialMethod.sum_cost_le_of_amortizedCost_le (potentialW w) (splayRun xs t)
    (fun j => (cost (xs j) (splayRun xs t j) : ℝ))
    (fun j => 3 * (Real.logb 2 (weight w t) - Real.logb 2 (w (xs j))) + 1) m (by
      intro j hj
      have hx : xs j ∈ splayRun xs t j := by
        rw [← BinarySearchTree.mem_inorder, inorder_splayRun, BinarySearchTree.mem_inorder]
        exact hmem j hj
      have h := amortized_cost_le_weighted hw (ordered_splayRun xs hord j) hx
      rw [weight_splayRun] at h
      simpa [PotentialMethod.amortizedCost, splayRun] using h)
  have h0 : potentialW w (splayRun xs t 0) ≤
      ((BinarySearchTree.inorder t).map (fun _ => Real.logb 2 (weight w t))).sum := by
    have := potentialW_le_card_mul hw t
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    rw [← BinarySearchTree.numNodes_eq_length_inorder]
    exact this
  have hm := sum_logb_le_potentialW hw (splayRun xs t m)
  rw [inorder_splayRun] at hm
  have hsplit : ((BinarySearchTree.inorder t).map
      (fun i => Real.logb 2 (weight w t) - Real.logb 2 (w i))).sum =
      ((BinarySearchTree.inorder t).map (fun _ => Real.logb 2 (weight w t))).sum -
        ((BinarySearchTree.inorder t).map (fun i => Real.logb 2 (w i))).sum := by
    simpa using Multiset.sum_map_sub (m := (BinarySearchTree.inorder t : Multiset α))
      (f := fun _ => Real.logb 2 (weight w t)) (g := fun i => Real.logb 2 (w i))
  rw [hsplit]
  linarith

/-- **Access frequency.**
For a sequence $x_0, x_1, \dots$ of keys and $m \ge 0$, the access frequency $q(i)$ of a key
$i$ is the number of indices $j < m$ with $x_j = i$.

Source: D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)
652–686, §2 (before Theorem 2). -/
def accessCount (xs : ℕ → α) (m : ℕ) (i : α) : ℕ :=
  ((Finset.range m).filter (fun j => xs j = i)).card

private theorem sum_range_eq_sum_inorder (xs : ℕ → α) {t : BinaryTree α}
    (hord : BinarySearchTree.Ordered t) (m : ℕ) (hmem : ∀ j < m, xs j ∈ t) (F : α → ℝ) :
    ∑ j ∈ Finset.range m, F (xs j) =
      ((BinarySearchTree.inorder t).map (fun i => (accessCount xs m i : ℝ) * F i)).sum := by
  have hnd : (BinarySearchTree.inorder t).Nodup :=
    (BinarySearchTree.ordered_inorder hord).imp (fun h => ne_of_lt h)
  have hmaps : ∀ j ∈ Finset.range m, xs j ∈ (BinarySearchTree.inorder t).toFinset := by
    intro j hj
    rw [List.mem_toFinset, BinarySearchTree.mem_inorder]
    exact hmem j (Finset.mem_range.mp hj)
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps, ← List.sum_toFinset _ hnd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **Static optimality of splay trees.** Let `t` be a search tree and `x₀, …, x_{m-1}` keys of
`t` such that every key of `t` is accessed, `q(i) ≥ 1` times. Then splaying successively at
`x₀, …, x_{m-1}` costs in total at most
`m + 3 ∑_{i ∈ t} q(i) log₂ (m / q(i)) + ∑_{i ∈ t} log₂ (m / q(i))`, which is
`O(m + ∑_i q(i) log (m / q(i)))`: within a constant factor of the cost of a static optimum
search tree for these frequencies (Sleator and Tarjan, *Self-adjusting binary search trees*,
J. ACM 32(3) (1985), §2, Theorem 2 (Static Optimality Theorem), proved as there by choosing the
weights `w(i) = q(i)`). -/
theorem static_optimality (xs : ℕ → α) {t : BinaryTree α} (hord : BinarySearchTree.Ordered t)
    (m : ℕ) (hmem : ∀ j < m, xs j ∈ t) (hall : ∀ i ∈ t, 1 ≤ accessCount xs m i) :
    (∑ j ∈ Finset.range m, (cost (xs j) (splayRun xs t j) : ℝ)) ≤
      m + 3 * ((BinarySearchTree.inorder t).map (fun i => (accessCount xs m i : ℝ) *
          (Real.logb 2 m - Real.logb 2 (accessCount xs m i)))).sum +
        ((BinarySearchTree.inorder t).map
          (fun i => Real.logb 2 m - Real.logb 2 (accessCount xs m i))).sum := by
  classical
  set q := accessCount xs m with hq
  let w : α → ℝ := fun i => if q i = 0 then 1 else (q i : ℝ)
  have hw : ∀ a, 0 < w a := by
    intro a
    by_cases h : q a = 0
    · simp [w, h]
    · simp only [w, ite_eq_right h]
      exact_mod_cast Nat.pos_of_ne_zero h
  have hwq : ∀ i ∈ t, w i = q i := by
    intro i hi
    have := hall i hi
    simp only [w, ite_eq_right (by omega : q i ≠ 0)]
  have hWm : weight w t = m := by
    rw [weight_eq_sum_inorder]
    have h1 : ((BinarySearchTree.inorder t).map w).sum =
        ((BinarySearchTree.inorder t).map (fun i => (q i : ℝ) * 1)).sum := by
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [mul_one]
      exact hwq i (BinarySearchTree.mem_inorder.mp hi)
    rw [h1, ← sum_range_eq_sum_inorder xs hord m hmem (fun _ => 1)]
    simp
  have key := access_sequence_le_weighted hw xs hord m hmem
  rw [hWm] at key
  have hF : ∀ F : ℝ → ℝ, ((BinarySearchTree.inorder t).map (fun i => F (w i))).sum =
      ((BinarySearchTree.inorder t).map (fun i => F (q i : ℝ))).sum := by
    intro F
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [hwq i (BinarySearchTree.mem_inorder.mp hi)]
  have hsum : ∑ j ∈ Finset.range m, (3 * (Real.logb 2 m - Real.logb 2 (w (xs j))) + 1) =
      m + 3 * ((BinarySearchTree.inorder t).map (fun i => (q i : ℝ) *
          (Real.logb 2 m - Real.logb 2 (q i)))).sum := by
    rw [sum_range_eq_sum_inorder xs hord m hmem
      (fun i => 3 * (Real.logb 2 m - Real.logb 2 (w i)) + 1)]
    have h2 : ((BinarySearchTree.inorder t).map (fun i => (q i : ℝ) *
        (3 * (Real.logb 2 m - Real.logb 2 (w i)) + 1))).sum =
        ((BinarySearchTree.inorder t).map (fun i => (q i : ℝ) *
          (3 * (Real.logb 2 m - Real.logb 2 (q i)) + 1))).sum := by
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [hwq i (BinarySearchTree.mem_inorder.mp hi)]
    rw [h2]
    have h3 : (m : ℝ) = ((BinarySearchTree.inorder t).map (fun i => (q i : ℝ) * 1)).sum := by
      rw [← sum_range_eq_sum_inorder xs hord m hmem (fun _ => 1)]
      simp
    simp only [mul_add, mul_left_comm _ (3 : ℝ), List.sum_map_add, List.sum_map_mul_left]
    linarith
  rw [hsum, hF (fun z => Real.logb 2 m - Real.logb 2 z)] at key
  exact key

end Weighted

end SplayTree
end Cslib.Algorithms.Lean
