/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
import Mathlib.Tactic

/-!
# Context-tree weighting

A forecaster reads a binary sequence $x_1, \dots, x_T$ one symbol at a time, after a fixed past of
$D$ symbols, and gives a probability to each next symbol. Context-tree weighting does it as follows.
For each word $s$ of at most $D$ symbols, count the ones $a_s$ and zeros $b_s$ that follow a context
ending with $s$, and give $s$ the Krichevsky–Trofimov mass $\mathrm{kt}(a_s, b_s)$ of these counts.
The weighted probability is $P_w(s) = \mathrm{kt}(a_s, b_s)$ for words of length $D$ and
$P_w(s) = \frac12 \mathrm{kt}(a_s, b_s) + \frac12 P_w(0s) P_w(1s)$ for shorter words, where $0s$ and
$1s$ add one older symbol in front of $s$; the probability of $x$ is $P_w$ of the empty word.

* `context`, `count`, `weighted`, `ctw`: the context of a symbol, the counts after a context, the
  weighted probability of a node, and that of the sequence.
* `Tree`, `Tree.depth`, `Tree.cost`, `Tree.leaves`, `Tree.cost_add_countP`: pruned binary trees,
  their depth, the cost $\Gamma_D(S)$, equal to $2|S| - 1$ minus the number of leaves at depth $D$
  for a tree $S$ with $|S|$ leaves and depth at most $D$, and the words of the leaves.
* `ctw_pos`, `ctw_snoc`, `sum_ctw`: for a past of $D$ symbols, `ctw` is a sequential probability:
  it is positive, the two continuations of a sequence share its probability, and the sequences of
  each length have total probability $1$.
* `prod_leaves_le_ctw`: for every pruned tree $S$ of depth at most $D$, the product of the masses
  at the leaves of $S$ is at most $2^{\Gamma_D(S)}$ times `ctw`.
* `exists_cons_suffix`: the step from a word to its two children.

**Reading.** For every pruned tree $S$ of depth at most $D$ at once, the weighted probability is at
least $2^{-\Gamma_D(S)}$ times the product of the Krichevsky–Trofimov masses of the counts at the
leaves of $S$: in bits, $\log_2$ of that product exceeds $\log_2$ of the weighted probability by at
most $\Gamma_D(S)$, and the forecaster needs no knowledge of $S$.

## References

* F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting Method: Basic
  Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.ContextTreeWeighting

open MathlibExt.Probability.Statistics Finset

/-- **Context of a symbol.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a binary sequence
$x_1, \dots, x_T$, the context of $x_t$ is the list of the $D$ symbols $x_{t-D}, \dots, x_{t-1}$
before it, the oldest first.

Source: introduced here. -/
def context {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) (t : Fin T) : List Bool :=
  List.ofFn fun k : Fin D => Fin.append past x ⟨t + k, by omega⟩

/-- **Counts after a context.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a binary
sequence $x_1, \dots, x_T$, a word $s$ and a symbol $b$, the number of times $t$ with $x_t = b$
whose context ends with $s$. For the empty word it counts all the times with $x_t = b$.

Source: introduced here. -/
def count {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) (s : List Bool) (b : Bool) : ℕ :=
  (univ.filter fun t => s <:+ context past x t ∧ x t = b).card

/-- **Weighted probability of a node.** For counts $(a_s, b_s)$ of ones and zeros at each word $s$,
a number $k$ of levels and a word $s$: with $k = 0$ levels the Krichevsky–Trofimov mass
$\mathrm{kt}(a_s, b_s)$; with $k + 1$ levels $\frac12 \mathrm{kt}(a_s, b_s) + \frac12 P(0s) P(1s)$,
where $0s$ and $1s$ add one older symbol in front of $s$ and $P$ uses $k$ levels.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
noncomputable def weighted (cnt : List Bool → Bool → ℕ) : ℕ → List Bool → ℝ
  | 0, s => ktMass (cnt s true) (cnt s false)
  | k + 1, s => ktMass (cnt s true) (cnt s false) / 2 +
      weighted cnt k (false :: s) * weighted cnt k (true :: s) / 2

/-- **Context-tree weighting probability.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a
binary sequence $x_1, \dots, x_T$, the weighted probability, with $D$ levels, of the empty word for
the counts after the contexts of $x$.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
noncomputable def ctw {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) : ℝ :=
  weighted (count past x) D []

-- The weighted probabilities are positive.
private theorem weighted_pos (cnt : List Bool → Bool → ℕ) : ∀ k s, 0 < weighted cnt k s
  | 0, s => ktMass_pos _ _
  | k + 1, s => by
    have := ktMass_pos (cnt s true) (cnt s false)
    have h1 := weighted_pos cnt k (false :: s)
    have h2 := weighted_pos cnt k (true :: s)
    simp only [weighted]
    positivity

/-- **For a past of $D$ symbols, the context-tree weighting probability of every sequence is
positive.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a binary sequence $x_1, \dots, x_T$,
the probability $P_w(x_1 \dots x_T)$ is positive.

Source: derived here. -/
theorem ctw_pos {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) : 0 < ctw past x :=
  weighted_pos _ D []

-- With no counts the weighted probability is `1`.
private theorem weighted_zero : ∀ k s, weighted (fun _ _ => 0) k s = 1
  | 0, s => by simp [weighted, ktMass_zero_zero]
  | k + 1, s => by simp only [weighted, ktMass_zero_zero, weighted_zero k]; norm_num

-- One more symbol `b` after the context `c` adds one to the counts of the suffixes of `c`.
private def addSymbol (cnt : List Bool → Bool → ℕ) (c : List Bool) (b : Bool) :
    List Bool → Bool → ℕ :=
  fun s b' => cnt s b' + if s <:+ c ∧ b = b' then 1 else 0

-- Off the path of the context, nothing changes.
private theorem weighted_addSymbol_of_not (cnt : List Bool → Bool → ℕ) (c : List Bool) (b : Bool) :
    ∀ k s, ¬ s <:+ c → weighted (addSymbol cnt c b) k s = weighted cnt k s
  | 0, s, hs => by simp [weighted, addSymbol, hs]
  | k + 1, s, hs => by
    have h0 : ∀ y : Bool, ¬ (y :: s) <:+ c := fun y h =>
      hs ((List.suffix_cons y s).trans h)
    simp only [weighted, addSymbol, hs, false_and, ite_false, add_zero,
      weighted_addSymbol_of_not cnt c b k _ (h0 false),
      weighted_addSymbol_of_not cnt c b k _ (h0 true)]

/-- **For a binary word $s$ that ends a longer word $c$, exactly one of the words $0s$ and $1s$ ends
$c$.** For binary words $s$ and $c$ such that $c$ ends with $s$ and is longer, there is a symbol $y$
such that $c$ ends with $y$ followed by $s$, and does not end with the other symbol followed by $s$.

Source: derived here. -/
theorem exists_cons_suffix {s c : List Bool} (hs : s <:+ c) (hl : s.length < c.length) :
    ∃ y, (y :: s) <:+ c ∧ ¬ ((!y) :: s) <:+ c := by
  obtain ⟨pre, rfl⟩ := hs
  rcases List.eq_nil_or_concat pre with rfl | ⟨L, y, rfl⟩
  · simp at hl
  simp only [List.concat_eq_append] at *
  have h1 : (y :: s) <:+ (L ++ [y] ++ s) := ⟨L, by simp⟩
  refine ⟨y, h1, fun h => ?_⟩
  have := List.IsSuffix.eq_of_length (List.suffix_of_suffix_length_le h h1 (by simp)) (by simp)
  simp at this

-- The weighted probability is a sequential probability.
private theorem weighted_addSymbol (cnt : List Bool → Bool → ℕ) (c : List Bool) :
    ∀ k s, s <:+ c → s.length + k = c.length →
      weighted (addSymbol cnt c false) k s + weighted (addSymbol cnt c true) k s =
        weighted cnt k s
  | 0, s, hs, _ => by
    simp only [weighted, addSymbol, hs, true_and]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.true_eq_false]
    rw [add_comm]
    exact ktMass_succ_add _ _
  | k + 1, s, hs, hl => by
    obtain ⟨y, hy, hny⟩ := exists_cons_suffix hs (by omega)
    have ih := weighted_addSymbol cnt c k (y :: s) hy (by simp; omega)
    have hoff : ∀ b, weighted (addSymbol cnt c b) k ((!y) :: s) = weighted cnt k ((!y) :: s) :=
      fun b => weighted_addSymbol_of_not cnt c b k _ hny
    have hkt : ktMass (addSymbol cnt c false s true) (addSymbol cnt c false s false) +
        ktMass (addSymbol cnt c true s true) (addSymbol cnt c true s false) =
          ktMass (cnt s true) (cnt s false) := by
      simp only [addSymbol, hs, true_and]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.true_eq_false]
      rw [add_comm]
      exact ktMass_succ_add _ _
    cases y
    · simp only [Bool.not_false] at hoff hny
      simp only [weighted, hoff]
      rw [← ih, ← hkt]
      ring
    · simp only [Bool.not_true] at hoff hny
      simp only [weighted, hoff]
      rw [← ih, ← hkt]
      ring

-- The context of the next symbol.
private def nextContext {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) : List Bool :=
  List.ofFn fun k : Fin D => Fin.append past x ⟨T + k, by omega⟩

-- A symbol added at the end does not change the earlier symbols.
private theorem append_snoc_of_lt {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) (b : Bool)
    (j : ℕ) (hj : j < D + T) :
    Fin.append past (Fin.snoc x b : Fin (T + 1) → Bool) ⟨j, by omega⟩ =
      Fin.append past x ⟨j, hj⟩ := by
  rcases Nat.lt_or_ge j D with h | h
  · rw [show (⟨j, _⟩ : Fin (D + (T + 1))) = Fin.castAdd (T + 1) ⟨j, h⟩ from rfl,
      show (⟨j, hj⟩ : Fin (D + T)) = Fin.castAdd T ⟨j, h⟩ from rfl, Fin.append_left,
      Fin.append_left]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (⟨D + m, _⟩ : Fin (D + (T + 1))) = Fin.natAdd D ⟨m, by omega⟩ from rfl,
      show (⟨D + m, hj⟩ : Fin (D + T)) = Fin.natAdd D ⟨m, by omega⟩ from rfl, Fin.append_right,
      Fin.append_right]
    exact Fin.snoc_castSucc (α := fun _ => Bool) (p := x) (x := b) (i := ⟨m, by omega⟩)

-- The counts after one more symbol.
private theorem count_snoc {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) (b : Bool)
    (s : List Bool) (b' : Bool) :
    count past (Fin.snoc x b : Fin (T + 1) → Bool) s b' =
      addSymbol (count past x) (nextContext past x) b s b' := by
  have hc : ∀ t : Fin T, context past (Fin.snoc x b : Fin (T + 1) → Bool) t.castSucc =
      context past x t := fun t => by
    simp only [context]
    congr 1
    funext k
    exact append_snoc_of_lt past x b _ (by omega)
  have hl : context past (Fin.snoc x b : Fin (T + 1) → Bool) (Fin.last T) =
      nextContext past x := by
    simp only [context, nextContext]
    congr 1
    funext k
    exact append_snoc_of_lt past x b _ (by omega)
  simp only [count, addSymbol, card_filter, Fin.sum_univ_castSucc, hc, hl, Fin.snoc_castSucc,
    Fin.snoc_last]

/-- **For a past of $D$ symbols, the context-tree weighting probabilities of the two continuations
of a sequence add up to its own probability.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a
binary sequence $x_1, \dots, x_T$,
$P_w(x_1 \dots x_T 0) + P_w(x_1 \dots x_T 1) = P_w(x_1 \dots x_T)$, where $P_w$ is the context-tree
weighting probability.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
theorem ctw_snoc {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) :
    ctw past (Fin.snoc x false : Fin (T + 1) → Bool) + ctw past (Fin.snoc x true) =
      ctw past x := by
  have h : ∀ b, count past (Fin.snoc x b : Fin (T + 1) → Bool) =
      addSymbol (count past x) (nextContext past x) b := fun b => by
    funext s b'; exact count_snoc past x b s b'
  simp only [ctw, h]
  exact weighted_addSymbol _ _ D [] List.nil_suffix (by simp [nextContext])

/-- **For a past of $D$ symbols, the context-tree weighting probabilities of the binary sequences of
length $T$ add up to $1$.** For a past of $D$ symbols and every $T \ge 0$, the sum of the
context-tree weighting probabilities of the $2^T$ binary sequences of length $T$ is $1$.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
theorem sum_ctw {D : ℕ} (past : Fin D → Bool) (T : ℕ) :
    ∑ x : Fin T → Bool, ctw past x = 1 := by
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have : ∀ x : Fin 0 → Bool, count past x = fun _ _ => 0 := fun x => by
      funext s b; simp [count]
    rw [ctw, this, weighted_zero]
  | succ T ih =>
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_bool, ← ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [add_comm]; exact ctw_snoc past x

/-- **Pruned binary trees.** A binary tree whose leaves are its nodes without children: either a
single leaf or a node with a left subtree and a right subtree.

Source: introduced here. -/
inductive Tree
  | leaf
  | node (l r : Tree)

namespace Tree

/-- **Depth of a tree.** For a binary tree, the length of its longest path from the root to a leaf:
$0$ for a single leaf.

Source: introduced here. -/
def depth : Tree → ℕ
  | leaf => 0
  | node l r => max l.depth r.depth + 1

/-- **Description cost of a tree.** For a binary tree $S$ and a number $k$ of levels, $\Gamma_k(S)$:
one for each node with children and one for each leaf above level $k$; for $k = D$ this is
$\Gamma_D(S)$, equal to $2|S| - 1$ minus the number of leaves at depth $D$, where $|S|$ is the
number of leaves, as proved below.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
def cost : Tree → ℕ → ℕ
  | leaf, k => if k = 0 then 0 else 1
  | node l r, k => 1 + l.cost (k - 1) + r.cost (k - 1)

/-- **Leaves of a tree as words.** For a binary tree $S$ and a word $s$ at its root, the list of the
words of its leaves, left to right: a single leaf gives $s$, and a node gives the leaves of its left
subtree at $0s$ followed by those of its right subtree at $1s$, where $0s$ and $1s$ add one older
symbol in front of $s$.

Source: introduced here. -/
def leaves : Tree → List Bool → List (List Bool)
  | leaf, s => [s]
  | node l r, s => l.leaves (false :: s) ++ r.leaves (true :: s)

end Tree

/-- **For a binary tree $S$ of depth at most $k$, $\Gamma_k(S)$ is $2|S| - 1$ minus the number of
leaves at depth $k$.** For a binary tree $S$ of depth at most $k$ and a word $s$ at its root,
$\Gamma_k(S)$ plus the number of leaves whose words are $k$ symbols longer than $s$, plus $1$, is
twice the number of leaves.

Source: derived here. -/
theorem Tree.cost_add_countP : ∀ (S : Tree) (k : ℕ) (s : List Bool), S.depth ≤ k →
    S.cost k + (S.leaves s).countP (fun u => decide (u.length = s.length + k)) + 1 =
      2 * (S.leaves s).length
  | .leaf, 0, s, _ => by simp [Tree.cost, Tree.leaves]
  | .leaf, k + 1, s, _ => by simp [Tree.cost, Tree.leaves]
  | .node l r, 0, s, h => by simp [Tree.depth] at h
  | .node l r, k + 1, s, h => by
    simp only [Tree.depth, Nat.add_le_add_iff_right, max_le_iff] at h
    have hl := Tree.cost_add_countP l k (false :: s) h.1
    have hr := Tree.cost_add_countP r k (true :: s) h.2
    simp only [List.length_cons, show s.length + 1 + k = s.length + (k + 1) by omega] at hl hr
    simp only [Tree.cost, Tree.leaves, List.countP_append, List.length_append,
      Nat.add_sub_cancel]
    omega

-- A pruned tree below the node `s` with `k` levels allowed.
private theorem prod_le_weighted (cnt : List Bool → Bool → ℕ) :
    ∀ (S : Tree) (k : ℕ) (s : List Bool), S.depth ≤ k →
      ((S.leaves s).map fun u => ktMass (cnt u true) (cnt u false)).prod ≤
        2 ^ S.cost k * weighted cnt k s
  | .leaf, 0, s, _ => by simp [Tree.leaves, Tree.cost, weighted]
  | .leaf, k + 1, s, _ => by
    have := (weighted_pos cnt k (false :: s)).le
    have := (weighted_pos cnt k (true :: s)).le
    simp only [Tree.leaves, Tree.cost, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, weighted, add_eq_zero, one_ne_zero, and_false, ite_false, pow_one]
    nlinarith
  | .node l r, 0, s, h => by simp [Tree.depth] at h
  | .node l r, k + 1, s, h => by
    simp only [Tree.depth, Nat.add_le_add_iff_right, max_le_iff] at h
    have hl := prod_le_weighted cnt l k (false :: s) h.1
    have hr := prod_le_weighted cnt r k (true :: s) h.2
    have hpl := (weighted_pos cnt k (false :: s)).le
    have hpr := (weighted_pos cnt k (true :: s)).le
    have hkt := (ktMass_pos (cnt s true) (cnt s false)).le
    simp only [Tree.leaves, Tree.cost, List.map_append, List.prod_append, weighted,
      Nat.add_sub_cancel, pow_add, pow_one]
    calc _ ≤ (2 ^ l.cost k * weighted cnt k (false :: s)) *
          (2 ^ r.cost k * weighted cnt k (true :: s)) := mul_le_mul hl hr (List.prod_nonneg
            fun a ha => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha; exact (ktMass_pos _ _).le)
            (by positivity)
      _ ≤ _ := by
        have : 0 ≤ 2 ^ l.cost k * 2 ^ r.cost k * ktMass (cnt s true) (cnt s false) := by
          positivity
        nlinarith

/-- **For a past of $D$ symbols and every pruned tree $S$ of depth at most $D$, the product of the
Krichevsky–Trofimov masses at the leaves of $S$ is at most $2^{\Gamma_D(S)}$ times the context-tree
weighting probability.** For a past of $D$ symbols $x_{1-D}, \dots, x_0$ and a binary sequence
$x_1, \dots, x_T$ and a binary tree $S$ of depth at most $D$ with leaves $s$,
$\prod_{s} \mathrm{kt}(a_s, b_s) \le 2^{\Gamma_D(S)} P_w(x)$, where $a_s$ and $b_s$
count the ones and zeros after the contexts that end with $s$, $\Gamma_D(S)$ is the cost of $S$ and
$P_w$ the context-tree weighting probability.

Source: in substance, F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree
Weighting Method: Basic Properties*, IEEE Transactions on Information Theory 41 (1995), 653–664. -/
theorem prod_leaves_le_ctw {D T : ℕ} (past : Fin D → Bool) (x : Fin T → Bool) (S : Tree)
    (hS : S.depth ≤ D) :
    ((S.leaves []).map fun s => ktMass (count past x s true) (count past x s false)).prod ≤
      2 ^ S.cost D * ctw past x :=
  prod_le_weighted _ S D [] hS

end MathlibExt.Probability.Statistics.ContextTreeWeighting
