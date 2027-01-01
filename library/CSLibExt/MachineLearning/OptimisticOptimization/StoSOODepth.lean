/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOO
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The depth reached by StoSOO along an optimal branch

Let `f` be locally smooth around a maximizer `x*` with respect to a semi-metric `ℓ`, and let `w`
bound the diameters of the cells of a hierarchical partition with branching factor `K`. For each
depth `l`, let `I_l` be the set of indices `i` of the nodes `(l, i)` with
`f (x_{l,i}) + 3 w l ≥ f x*`.
Consider a run of StoSOO with `k` evaluations at a node's center before its expansion, counting
the evaluations at all the nodes with that center, maximal depth `H`, budget `n` and confidence
level `δ`, on the event that the averages of the rewards are within their confidence
widths of `f`, and let `ε = (log (n k / δ) / (2 k)) ^ (1/2)`. If at most `m` nodes of depth at
most `H - 1` share a center and `4 K H m ≤ k`, then for every `h ≤ H` with
`2 ε (K H m) ^ (1/2) ≤ w h` and every `t ≤ n` with `t > 2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|`, the
run expands a node whose cell contains `x*` and whose depth is at least `h` before its evaluation
number `t`. This corrects the depth lemma of the 2013 paper, which counts too few evaluations, and
the monograph's reduction of StoSOO to an SOO with at least `n / k` expansions, which fails for
StoSOO.

## Main statements

* `StoSOO.IsRun.exists_expanded_mem_cell_le_fst`: the depth reached by StoSOO along an optimal
  branch.

## Implementation notes

The proof is deterministic and follows the sweeps of the run. A step that acts is one that
evaluates or expands the leaf it takes (`StoSOO.Acts`, `StoSOO.pick`). The first `2 k + 1` steps
evaluate the center of the root `k` times and expand it (`StoSOO.state_two_mul_add_one`), and
every later sweep makes at most `H` evaluations (`StoSOO.length_evals_sweep_le`). Suppose that no
node of depth at least `h` along the branch of `x*` is expanded before the evaluation `t`. Then
every later sweep that ends before it has a good action (`StoSOO.exists_isGood_sweep`): a step that
acts on a leaf of depth `l ∈ [1, h]` whose b-value is at least `f x* - w l`. Indeed, let `g ≤ h` be
the least depth whose node along the branch of `x*` is not expanded; that node is a leaf at the
depth `g` of the sweep, of b-value at least `f x* - w g`, so the step at the depth `g` acts on a
leaf of b-value at least as large, unless `v_max`, set by an earlier action of the sweep, is
larger still. The good actions are counted (`StoSOO.card_isGood_le`): expansions are of distinct
nodes `(l, i)` with `i ∈ I_l`; evaluations with a count `u ∈ [1, k - 1]` of a node with `i ∈ I_l`
are distinct pairs `(node, u)`; and the other evaluations have a count `u < ε² k / w(h)²` at one of
the centers of the nodes of depths `1, …, H` of the tree at the step reached. Those centers are at
most `K m / k` times the number of all the evaluations made by that step, the root's included
(`StoSOO.card_points_le`), as each node of depth at most `H - 1` with a child in that tree has `k`
evaluations at its center. Counting the evaluations of the sweeps then bounds `t`.

## References

* M. Valko, A. Carpentier and R. Munos, *Stochastic Simultaneous Optimistic Optimization*,
  Proceedings of the 30th International Conference on Machine Learning, PMLR 28(2), 2013,
  19–27, Definition 2 and Lemma 2.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.2.1, the reduction of StoSOO to an `ε`-optimistic SOO and Lemma 4.4.
-/

@[expose] public section

open Finset unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

namespace StoSOO

variable {X : Type*} {K : ℕ}

/-! ### The action of a step -/

section Steps

variable (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
  (b : List (Node K) → Node K → EReal)

/- The leaf that a step at the state `s` takes, with the rule `τ` and the b-values `b`: the leaf
of depth `s.level` of largest b-value that `τ` chooses (the root when there is none). -/
noncomputable def pick (s : State K) : Node K := τ.argmax (leaves s.tree s.level) (b s.evals)

/- A step at the state `s` acts, that is evaluates or expands the leaf it takes: its depth is at
most the largest depth of the sweep, the tree has leaves of that depth, and `v_max` is at most the
b-value of the leaf it takes. -/
def Acts (s : State K) : Prop :=
  s.level ≤ s.top ∧ (leaves s.tree s.level).Nonempty ∧ s.vmax ≤ b s.evals (pick τ b s)

variable {τ b} in
theorem pick_mem_leaves {s : State K} (h : Acts τ b s) : pick τ b s ∈ leaves s.tree s.level :=
  τ.argmax_mem h.2.1 _

/- At a depth at most the largest depth of the sweep, a step that does not act moves to the next
depth and changes nothing else. -/
theorem step_of_not_acts {s : State K} (hl : s.level ≤ s.top) (h : ¬ Acts τ b s) :
    step P k H τ b s = (⟨s.tree, s.level + 1, s.top, s.vmax, s.evals⟩, none) := by
  unfold Acts at h
  grind [step, pick]

/- A step that acts on a leaf whose center has fewer than `k` evaluations evaluates it. -/
theorem step_of_acts_of_lt {s : State K} (h : Acts τ b s)
    (hc : count P s.evals (point P (pick τ b s)) < k) :
    step P k H τ b s = (⟨s.tree, s.level + 1, s.top, b s.evals (pick τ b s),
      s.evals ++ [pick τ b s]⟩, some (.eval (pick τ b s))) := by
  unfold Acts at h
  grind [step, pick]

/- A step that acts on a leaf whose center has at least `k` evaluations expands it. -/
theorem step_of_acts_of_le {s : State K} (h : Acts τ b s)
    (hc : k ≤ count P s.evals (point P (pick τ b s))) :
    step P k H τ b s = (⟨s.tree ∪ univ.image (pick τ b s).child, s.level + 1, s.top,
      b s.evals (pick τ b s), s.evals⟩, some (.expand (pick τ b s))) := by
  unfold Acts at h
  grind [step, pick]

/- A step keeps the tree and the evaluations, or acts and evaluates the leaf it takes, whose
center has fewer than `k` evaluations, or acts and expands it, its center having at least `k`
evaluations. -/
theorem step_cases (s : State K) :
    ((step P k H τ b s).1.tree = s.tree ∧ (step P k H τ b s).1.evals = s.evals) ∨
    (Acts τ b s ∧ count P s.evals (point P (pick τ b s)) < k ∧
      (step P k H τ b s).1.tree = s.tree ∧
      (step P k H τ b s).1.evals = s.evals ++ [pick τ b s]) ∨
    (Acts τ b s ∧ k ≤ count P s.evals (point P (pick τ b s)) ∧
      (step P k H τ b s).1.tree = s.tree ∪ univ.image (pick τ b s).child ∧
      (step P k H τ b s).1.evals = s.evals) := by
  by_cases ha : Acts τ b s
  · grind only [step_of_acts_of_lt, step_of_acts_of_le]
  · grind only [step_of_top_lt, step_of_not_acts]

/-! ### Invariants of the steps -/

theorem length_evals_mono {j j' : ℕ} (h : j ≤ j') :
    (state P k H τ b j).evals.length ≤ (state P k H τ b j').evals.length :=
  (evals_prefix_state P k H τ b h).length_le

theorem length_evals_succ_le (j : ℕ) :
    (state P k H τ b (j + 1)).evals.length ≤ (state P k H τ b j).evals.length + 1 := by
  grind [state_succ, step_evals]

/- The count at every point grows with the number of steps. -/
theorem count_mono {j j' : ℕ} (h : j ≤ j') (x : X) :
    count P (state P k H τ b j).evals x ≤ count P (state P k H τ b j').evals x :=
  count_le_of_prefix P (evals_prefix_state P k H τ b h) x

/- If a child is in the tree after a step, either it was already there or the step expanded its
parent with at least `k` evaluations at its center and added all its children. -/
private theorem child_mem_succ {a : Node K} {c : Fin K} {j : ℕ}
    (h : a.child c ∈ (state P k H τ b (j + 1)).tree) :
    a.child c ∈ (state P k H τ b j).tree ∨ (Acts τ b (state P k H τ b j) ∧
      a = pick τ b (state P k H τ b j) ∧ k ≤ count P (state P k H τ b j).evals (point P a) ∧
      ∀ c', a.child c' ∈ (state P k H τ b (j + 1)).tree) := by
  rw [state_succ] at h ⊢
  rcases step_cases P k H τ b (state P k H τ b j) with ⟨ht, -⟩ | ⟨-, -, ht, -⟩ | ⟨ha, hc, ht, -⟩
  · exact Or.inl (ht ▸ h)
  · exact Or.inl (ht ▸ h)
  · rw [ht] at h ⊢
    refine (mem_union.1 h).imp_right fun h ↦ ?_
    obtain ⟨c'', -, he⟩ := mem_image.1 h
    obtain ⟨rfl, -⟩ := Node.child_inj.1 he
    exact ⟨ha, rfl, hc, fun c' ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ c'))⟩

/- A node with one child in the tree of StoSOO, after any number of steps, has all its children in
that tree. -/
theorem child_mem_of_child_mem {a : Node K} {c : Fin K} :
    ∀ {j : ℕ}, a.child c ∈ (state P k H τ b j).tree →
      ∀ c' : Fin K, a.child c' ∈ (state P k H τ b j).tree
  | 0, h, _ => absurd (mem_singleton.1 h) (Node.child_ne_root _ _)
  | j + 1, h, c' => (child_mem_succ P k H τ b h).elim
      (fun h ↦ tree_mono P k H τ b (Nat.le_succ j) (child_mem_of_child_mem h c')) (·.2.2.2 c')

/- A node with a child in the tree of StoSOO, after any number of steps, has at least `k`
evaluations at its center. -/
theorem le_count_of_child_mem {a : Node K} {c : Fin K} :
    ∀ {j : ℕ}, a.child c ∈ (state P k H τ b j).tree →
      k ≤ count P (state P k H τ b j).evals (point P a)
  | 0, h => absurd (mem_singleton.1 h) (Node.child_ne_root _ _)
  | j + 1, h => ((child_mem_succ P k H τ b h).elim le_count_of_child_mem (·.2.2.1)).trans
      (count_mono P k H τ b (Nat.le_succ j) _)

/- A node with a child in the tree of StoSOO, after any number of steps, is in that tree. -/
theorem mem_of_child_mem {j : ℕ} {a : Node K} {c : Fin K}
    (h : a.child c ∈ (state P k H τ b j).tree) : a ∈ (state P k H τ b j).tree := by
  obtain ⟨t, ht⟩ := isExplorationTree_tree P k H τ b j
  rcases ht.eq_root_or_exists_child (mem_coe.2 h) with h' | ⟨p, hp, c', hpc⟩
  · exact absurd h' (Node.child_ne_root _ _)
  · obtain ⟨rfl, -⟩ := Node.child_inj.1 hpc
    exact mem_coe.1 hp

/- A node of the tree of StoSOO, after any number of steps, other than the root is a child of a
node of that tree. -/
theorem exists_child_eq {j : ℕ} {a : Node K} (ha : a ∈ (state P k H τ b j).tree)
    (h0 : a ≠ Node.root) : ∃ p ∈ (state P k H τ b j).tree, ∃ c, p.child c = a := by
  obtain ⟨t, ht⟩ := isExplorationTree_tree P k H τ b j
  exact (ht.eq_root_or_exists_child (mem_coe.2 ha)).resolve_left h0

/- After a step that expands a leaf, that leaf has a child in the tree at every later step. -/
theorem child_mem_of_expand {i j : ℕ} (hij : i < j) (ha : Acts τ b (state P k H τ b i))
    (hc : k ≤ count P (state P k H τ b i).evals (point P (pick τ b (state P k H τ b i))))
    (c : Fin K) : (pick τ b (state P k H τ b i)).child c ∈ (state P k H τ b j).tree := by
  refine tree_mono P k H τ b (Nat.succ_le_of_lt hij) ?_
  rw [state_succ, step_of_acts_of_le P k H τ b ha hc]
  exact mem_union_right _ (mem_image_of_mem _ (mem_univ c))

/- After a step that evaluates the center `x` of a leaf, the count at `x` is larger at every later
step. -/
theorem count_lt_of_eval {i j : ℕ} (hij : i < j) (ha : Acts τ b (state P k H τ b i))
    (hc : count P (state P k H τ b i).evals (point P (pick τ b (state P k H τ b i))) < k) :
    count P (state P k H τ b i).evals (point P (pick τ b (state P k H τ b i))) <
      count P (state P k H τ b j).evals (point P (pick τ b (state P k H τ b i))) := by
  refine lt_of_lt_of_le ?_ (count_mono P k H τ b (Nat.succ_le_of_lt hij) _)
  rw [state_succ, step_of_acts_of_lt P k H τ b ha hc, count_append_singleton]
  simp

end Steps

/-! ### Accurate estimates -/

section Accuracy

variable {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {f : X → ℝ} {y : ℕ → I}
  {ev : List (Node K)}

/- On accurate estimates for `f`, the b-value of every node is at least the value of `f` at its
center. -/
theorem coe_le_bValue (hacc : Accurate P k n δ f y ev) (a : Node K) :
    ((f (point P a) : ℝ) : EReal) ≤ bValue P k n δ y ev a := by
  by_cases hc : count P ev (point P a) = 0
  · rw [bValue_of_count_eq_zero hc]
    exact le_top
  · rw [bValue_eq_of_count_ne_zero hc, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 (hacc _ hc)).1]

/- On accurate estimates for `f`, the b-value of a node whose center has `u ≥ 1` evaluations is at
most the value of `f` there plus twice the width of `u`. -/
theorem bValue_le (hacc : Accurate P k n δ f y ev) {a : Node K}
    (hc : count P ev (point P a) ≠ 0) :
    bValue P k n δ y ev a ≤
      ((f (point P a) + 2 * width k n δ (count P ev (point P a)) : ℝ) : EReal) := by
  rw [bValue_eq_of_count_ne_zero hc, EReal.coe_le_coe_iff]
  linarith [(abs_le.1 (hacc _ hc)).2]

end Accuracy

/- For `log (n k / δ) ≥ 0` and `1 ≤ k ≤ u`, the width of `u` is at most `ε`. -/
theorem width_le_eps {k n : ℕ} {δ : ℝ} (hL : 0 ≤ Real.log (n * k / δ)) (hk : 0 < k) {u : ℕ}
    (hu : k ≤ u) : width k n δ u ≤ eps k n δ := by
  rw [eps, width_eq_sqrt, width_eq_sqrt]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL (by positivity) ?_)
  have : (k : ℝ) ≤ u := by exact_mod_cast hu
  linarith

/- For `v > 0` and `u ≥ 1`, if the width of `u` exceeds `v`, then
`u < log (n k / δ) / (2 v ^ 2)`. -/
theorem lt_of_lt_width {k n : ℕ} {δ : ℝ} {u : ℕ} {v : ℝ} (hv : 0 < v) (hu : 0 < u)
    (h : v < width k n δ u) : (u : ℝ) < Real.log (n * k / δ) / (2 * v ^ 2) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  rw [width_eq_sqrt, Real.lt_sqrt hv.le, lt_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-! ### The nodes along the branch of a point -/

/- The node of depth `l` whose cell contains the point `x`. -/
noncomputable def nodeOf (P : HierarchicalPartition X K) (x : X) (l : ℕ) : Node K :=
  ⟨l, (P.existsUnique_mem_cell l x).exists.choose⟩

theorem mem_cell_nodeOf (P : HierarchicalPartition X K) (x : X) (l : ℕ) :
    x ∈ P.cell (nodeOf P x l).1 (nodeOf P x l).2 :=
  (P.existsUnique_mem_cell l x).exists.choose_spec

/- A node whose cell contains `x` is the node of its depth along the branch of `x`. -/
theorem eq_nodeOf {P : HierarchicalPartition X K} {x : X} {a : Node K}
    (h : x ∈ P.cell a.1 a.2) : a = nodeOf P x a.1 :=
  Node.ext_iff'.2 ⟨rfl, congrArg Fin.val
    ((P.existsUnique_mem_cell a.1 x).unique h (mem_cell_nodeOf P x a.1))⟩

theorem nodeOf_zero (P : HierarchicalPartition X K) (x : X) : nodeOf P x 0 = Node.root :=
  (eq_nodeOf (a := Node.root) ((P.cell_zero _).symm ▸ Set.mem_univ x)).symm

/- The node of depth `l + 1` along the branch of `x` is a child of that of depth `l`. -/
theorem exists_child_nodeOf (P : HierarchicalPartition X K) (x : X) (l : ℕ) :
    ∃ c, (nodeOf P x l).child c = nodeOf P x (l + 1) := by
  have hm : x ∈ P.cell l (nodeOf P x l).2 := mem_cell_nodeOf P x l
  rw [← P.iUnion_children l (nodeOf P x l).2, Set.mem_iUnion] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, eq_nodeOf (a := (nodeOf P x l).child c) hc⟩

/- Let `f` satisfy `f x ≤ f x*` and `f x* - f x ≤ ℓ x x*` for every `x`, and let `w` bound the
diameters of the cells (`BoundsDiameters`). Then the node of depth `l` along the branch of `x*`
has `f x* - w l ≤ f` at its center. -/
theorem sub_le_nodeOf {P : HierarchicalPartition X K} {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X}
    (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) (l : ℕ) : f xstar - w l ≤ f (point P (nodeOf P xstar l)) := by
  exact sub_le_comm.2 ((hf _).2.trans (hw.2.2 l _ xstar (mem_cell_nodeOf P xstar l)))

/-! ### The expansion of the root -/

theorem leaves_singleton_root : leaves ({Node.root} : Finset (Node K)) 0 = {Node.root} := by
  ext a
  simp only [leaves, mem_filter, mem_singleton]
  grind [Node.root, Node.child]

theorem depth_singleton_root : depth (({Node.root} : Finset (Node K)) : Set (Node K)) = 0 := by
  rw [depth_coe]
  simp [Node.root]

theorem depth_singleton_root' : depth ({Node.root} : Set (Node K)) = 0 := by
  rw [← coe_singleton, depth_singleton_root]

section Root

variable (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (y : ℕ → I)

private theorem pick_root (s : ℕ) :
    let st : State K := ⟨{Node.root}, 0, 0, 0, List.replicate s Node.root⟩
    pick τ (bValue P k n δ y) st = Node.root ∧ Acts τ (bValue P k n δ y) st ∧
      count P st.evals (point P Node.root) = s := by
  unfold Acts
  simp only [pick, leaves_singleton_root]
  exact ⟨τ.argmax_singleton _ _, ⟨le_rfl, singleton_nonempty _, bValue_nonneg _ _ _ _ _ _ _⟩, by
    rw [count_root_eq_length P _ fun a ha ↦ List.eq_of_mem_replicate ha, List.length_replicate]⟩

/- For `k ≥ 1`, after `2 s` steps, for `s ≤ k`, StoSOO has evaluated the center of the root `s`
times and is at the start of a sweep over the depth `0`. -/
theorem state_two_mul (hk : 1 ≤ k) :
    ∀ s ≤ k, state P k H τ (bValue P k n δ y) (2 * s) =
      ⟨{Node.root}, 0, 0, 0, List.replicate s Node.root⟩
  | 0, _ => by simp [state, init, depth_singleton_root']
  | s + 1, hs => by
    obtain ⟨hp, ha, hc⟩ := pick_root P k n δ τ y s
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, state_succ, state_succ,
      state_two_mul hk s (by omega), step_of_acts_of_lt P k H τ _ ha (by rw [hp, hc]; omega),
      step_of_top_lt P k H τ _ (by simp)]
    simp [hp, depth_singleton_root', List.replicate_succ']

/- For `k ≥ 1`, after `2 k + 1` steps, StoSOO has expanded the root, after `k` evaluations of its
center. -/
theorem state_two_mul_add_one (hk : 1 ≤ k) :
    state P k H τ (bValue P k n δ y) (2 * k + 1) =
      ⟨{Node.root} ∪ univ.image Node.root.child, 1, 0,
        bValue P k n δ y (List.replicate k Node.root) Node.root, List.replicate k Node.root⟩ := by
  obtain ⟨hp, ha, hc⟩ := pick_root P k n δ τ y k
  rw [state_succ, state_two_mul P k H n δ τ y hk k le_rfl,
    step_of_acts_of_le P k H τ _ ha (by rw [hp, hc])]
  simp [hp]

/- For `k ≥ 1`, after `2 k + 2` steps, a sweep starts, with `k` evaluations, at the level `0`,
with `v_max = 0`, the largest depth `min (depth T) H` and every child of the root in the tree
`T`. -/
theorem state_two_mul_add_two (hk : 1 ≤ k) :
    (state P k H τ (bValue P k n δ y) (2 * k + 2)).level = 0 ∧
      (state P k H τ (bValue P k n δ y) (2 * k + 2)).vmax = 0 ∧
      (state P k H τ (bValue P k n δ y) (2 * k + 2)).top =
        min (depth ((state P k H τ (bValue P k n δ y) (2 * k + 2)).tree : Set (Node K))) H ∧
      (state P k H τ (bValue P k n δ y) (2 * k + 2)).evals.length = k ∧
      ∀ c, Node.root.child c ∈ (state P k H τ (bValue P k n δ y) (2 * k + 2)).tree := by
  rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, state_succ, state_two_mul_add_one P k H n δ τ y hk,
    step_of_top_lt P k H τ _ (by simp)]
  exact ⟨rfl, rfl, rfl, List.length_replicate, fun c ↦
    mem_union_right _ (mem_image_of_mem _ (mem_univ c))⟩

end Root

/-! ### Sweeps -/

section Sweeps

variable (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
  (b : List (Node K) → Node K → EReal)

/- When the root has a child in a finite set `T` of nodes, `T` has no leaf of depth `0`. -/
theorem leaves_zero_eq_empty {T : Finset (Node K)} {c : Fin K} (h : Node.root.child c ∈ T) :
    leaves T 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  obtain ⟨-, h0, hleaf⟩ := mem_filter.1 ha
  rw [Node.eq_root_of_fst_eq_zero h0] at hleaf
  exact hleaf c h

/- In a sweep that starts at the step `j`, at the level `0` with `v_max = 0`, the value `v_max`
after `i ≤ top + 1` more steps is `0` or the b-value of the leaf taken by a step `j + l`, `l < i`,
that acts. -/
theorem vmax_sweep {j : ℕ} (hj : (state P k H τ b j).level = 0)
    (hv : (state P k H τ b j).vmax = 0) :
    ∀ i ≤ (state P k H τ b j).top + 1, (state P k H τ b (j + i)).vmax = 0 ∨
      ∃ l < i, Acts τ b (state P k H τ b (j + l)) ∧
        (state P k H τ b (j + i)).vmax =
          b (state P k H τ b (j + l)).evals (pick τ b (state P k H τ b (j + l)))
  | 0, _ => Or.inl hv
  | i + 1, hi => by
    have hlev := state_add_of_level_eq_zero P k H τ b hj i (by omega)
    rw [← add_assoc, state_succ]
    by_cases ha : Acts τ b (state P k H τ b (j + i))
    · refine Or.inr ⟨i, by omega, ha, ?_⟩
      rcases lt_or_ge (count P (state P k H τ b (j + i)).evals
        (point P (pick τ b (state P k H τ b (j + i))))) k with hc | hc
      · rw [step_of_acts_of_lt P k H τ b ha hc]
      · rw [step_of_acts_of_le P k H τ b ha hc]
    · rw [step_of_not_acts P k H τ b (by omega) ha]
      exact (vmax_sweep hj hv i (by omega)).imp_right fun ⟨l, hl, h⟩ ↦ ⟨l, by omega, h⟩

/- When the root has a child in the tree at the start `j` of a sweep, at the level `0`, the sweep
makes at most `H` evaluations: the next sweep starts with at most `H` more evaluations. -/
theorem length_evals_sweep_le {j : ℕ} (hj : (state P k H τ b j).level = 0) {c : Fin K}
    (hroot : Node.root.child c ∈ (state P k H τ b j).tree) :
    (state P k H τ b (j + (state P k H τ b j).top + 2)).evals.length ≤
      (state P k H τ b j).evals.length + H := by
  have h1 : (state P k H τ b (j + 1)).evals = (state P k H τ b j).evals := by
    grind [state_succ, step_evals, leaves_zero_eq_empty]
  have h2 : ∀ i, (state P k H τ b (j + 1 + i)).evals.length ≤
      (state P k H τ b j).evals.length + i := by
    intro i
    induction i <;> grind [length_evals_succ_le]
  have h3 := state_add_top_add_two P k H τ b hj
  have h4 := top_le_state P k H τ b j
  grind

/- In a sweep that starts at the step `j`, at the level `0`, let `a` be a node of depth at most the
largest depth of the sweep with no child in the tree at the step `j`. Then `a` has no child in the
tree after `i ≤ a.1` more steps: the steps before the depth `a.1` expand only leaves of smaller
depths. -/
theorem no_child_sweep {j : ℕ} (hj : (state P k H τ b j).level = 0) {a : Node K}
    (ha0 : ∀ c, a.child c ∉ (state P k H τ b j).tree) (hg : a.1 ≤ (state P k H τ b j).top) :
    ∀ i ≤ a.1, ∀ c, a.child c ∉ (state P k H τ b (j + i)).tree
  | 0, _, c => ha0 c
  | i + 1, hi, c => fun hmem ↦ by
    have hlev := state_add_of_level_eq_zero P k H τ b hj i (by omega)
    rcases child_mem_succ P k H τ b (j := j + i) hmem with h | ⟨ha, rfl, -⟩
    · exact no_child_sweep hj ha0 hg i (by omega) c h
    · have := (mem_leaves.1 (pick_mem_leaves ha)).1
      omega

/- The numbers `rootSweep 0 = 2 k + 2` and `rootSweep (s + 1) = rootSweep s + top + 2`, where `top`
is the largest depth of the state after `rootSweep s` steps, for any b-values `b`. For StoSOO's
b-values (`bValue`) and `1 ≤ k`, these are the steps at which the sweeps after the expansion of the
root start (`state_two_mul_add_two`, `rootSweep_spec`); for other b-values the root need not be
expanded. -/
noncomputable def rootSweep : ℕ → ℕ
  | 0 => 2 * k + 2
  | s + 1 => rootSweep s + (state P k H τ b (rootSweep s)).top + 2

theorem le_rootSweep : ∀ s, s ≤ rootSweep P k H τ b s
  | 0 => Nat.zero_le _
  | s + 1 => by
    have := le_rootSweep s
    rw [rootSweep]
    omega

theorem rootSweep_mono {s s' : ℕ} (h : s ≤ s') :
    rootSweep P k H τ b s ≤ rootSweep P k H τ b s' := by
  induction h <;> grind [rootSweep]

end Sweeps

section RootSweeps

variable (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (y : ℕ → I)

/- For `k ≥ 1`, each sweep after the expansion of the root starts at the level `0`, with
`v_max = 0`, the largest depth `min (depth T) H` for the tree `T`, at least `k` evaluations, and a
child of the root in `T`. -/
theorem rootSweep_spec (hk : 1 ≤ k) (s : ℕ) :
    (state P k H τ (bValue P k n δ y) (rootSweep P k H τ (bValue P k n δ y) s)).level = 0 ∧
      (state P k H τ (bValue P k n δ y) (rootSweep P k H τ (bValue P k n δ y) s)).vmax = 0 ∧
      (state P k H τ (bValue P k n δ y) (rootSweep P k H τ (bValue P k n δ y) s)).top =
        min (depth ((state P k H τ (bValue P k n δ y)
          (rootSweep P k H τ (bValue P k n δ y) s)).tree : Set (Node K))) H ∧
      k ≤ (state P k H τ (bValue P k n δ y) (rootSweep P k H τ (bValue P k n δ y) s)).evals.length ∧
      ∀ c, Node.root.child c ∈
        (state P k H τ (bValue P k n δ y) (rootSweep P k H τ (bValue P k n δ y) s)).tree := by
  induction s with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := state_two_mul_add_two P k H n δ τ y hk
    exact ⟨h1, h2, h3, h4.ge, h5⟩
  | succ s ih =>
    obtain ⟨h1, -, -, h4, h5⟩ := ih
    have he := state_add_top_add_two P k H τ (bValue P k n δ y) h1
    have hmono := rootSweep_mono P k H τ (bValue P k n δ y) (Nat.le_succ s)
    refine ⟨?_, ?_, ?_, h4.trans (length_evals_mono P k H τ _ hmono),
      fun c ↦ tree_mono P k H τ _ hmono (h5 c)⟩ <;> rw [rootSweep, he]

end RootSweeps

/-! ### Good actions -/

/- The step `i` of StoSOO, with the b-values `b`, is a good action for the function `f`, the
point `x*`, the function `w` and the depth `h`: it acts on a leaf `(l, j)` with `1 ≤ l ≤ h` whose
b-value is at least `f x* - w l`. -/
def IsGood (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (f : X → ℝ) (xstar : X) (w : ℕ → ℝ) (h i : ℕ) : Prop :=
  Acts τ b (state P k H τ b i) ∧ 1 ≤ (pick τ b (state P k H τ b i)).1 ∧
    (pick τ b (state P k H τ b i)).1 ≤ h ∧
    ((f xstar - w (pick τ b (state P k H τ b i)).1 : ℝ) : EReal) ≤
      b (state P k H τ b i).evals (pick τ b (state P k H τ b i))

section Good

variable {P : HierarchicalPartition X K} {k H n : ℕ} {δ : ℝ} {τ : TieRule K} {y : ℕ → I}

/- Let `ℓ` be a semi-metric on `X`, let `f` satisfy `f x ≤ f x*` and `f x* - f x ≤ ℓ x x*` for every
`x`, let `w` bound the diameters of the cells (`BoundsDiameters`), and let `h ≤ H`. Consider a sweep
of StoSOO that starts at the step `j`, at the level `0`, with `v_max = 0` and the largest depth
`min (depth T) H` for the tree `T`, where the root has a child, and the node of depth `h` along the
branch of `x*` has none. If the estimates are accurate for `f` at every step of the sweep, then the
sweep has a good action (`IsGood`) for `f`, `x*`, `w` and `h`. -/
theorem exists_isGood_sweep {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X}
    (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {h : ℕ} (hh : h ≤ H) {j : ℕ}
    (hj : (state P k H τ (bValue P k n δ y) j).level = 0)
    (hv : (state P k H τ (bValue P k n δ y) j).vmax = 0)
    (htop : (state P k H τ (bValue P k n δ y) j).top =
      min (depth ((state P k H τ (bValue P k n δ y) j).tree : Set (Node K))) H)
    {c₀ : Fin K} (hroot : Node.root.child c₀ ∈ (state P k H τ (bValue P k n δ y) j).tree)
    (hacc : ∀ i ≤ (state P k H τ (bValue P k n δ y) j).top + 1,
      Accurate P k n δ f y (state P k H τ (bValue P k n δ y) (j + i)).evals)
    (hno : ∀ c, (nodeOf P xstar h).child c ∉ (state P k H τ (bValue P k n δ y) j).tree) :
    ∃ i < (state P k H τ (bValue P k n δ y) j).top + 2,
      IsGood P k H τ (bValue P k n δ y) f xstar w h (j + i) := by
  classical
  set b := bValue P k n δ y with hb
  have hw_anti : Antitone w := antitone_nat_of_succ_le hw.2.1
  have hp : ∃ l, ∀ c, (nodeOf P xstar l).child c ∉ (state P k H τ b j).tree := ⟨h, hno⟩
  set g := Nat.find hp with hg
  have hg_spec : ∀ c, (nodeOf P xstar g).child c ∉ (state P k H τ b j).tree := Nat.find_spec hp
  have hg_le : g ≤ h := Nat.find_min' hp hno
  have hg_pos : 1 ≤ g := by
    grind [nodeOf_zero]
  -- The node of depth `g` along the branch of `x*` is a leaf of the tree.
  obtain ⟨cp, hcp⟩ : ∃ c, (nodeOf P xstar (g - 1)).child c ∈ (state P k H τ b j).tree := by
    simpa using Nat.find_min hp (show g - 1 < g by omega)
  obtain ⟨c1, hc1⟩ := exists_child_nodeOf P xstar (g - 1)
  rw [Nat.sub_add_cancel hg_pos] at hc1
  have hmem : nodeOf P xstar g ∈ (state P k H τ b j).tree := by
    rw [← hc1]
    exact child_mem_of_child_mem P k H τ b hcp c1
  have hgtop : g ≤ (state P k H τ b j).top := by
    rw [htop]
    exact le_min (le_depth (state P k H τ b j).tree.finite_toSet (mem_coe.2 hmem))
      (hg_le.trans hh)
  obtain ⟨hlev, htop'⟩ := state_add_of_level_eq_zero P k H τ b hj g (by omega)
  have hleaf : nodeOf P xstar g ∈
      leaves (state P k H τ b (j + g)).tree (state P k H τ b (j + g)).level := by
    rw [hlev, mem_leaves]
    exact ⟨rfl, tree_mono P k H τ b (Nat.le_add_right j g) hmem,
      no_child_sweep P k H τ b hj hg_spec hgtop g le_rfl⟩
  -- The leaf taken at the depth `g` has b-value at least `f x* - w g`.
  have hfo : ((f xstar - w g : ℝ) : EReal) ≤
      b (state P k H τ b (j + g)).evals (pick τ b (state P k H τ b (j + g))) :=
    (EReal.coe_le_coe_iff.2 (sub_le_nodeOf hf hw g)).trans
      ((coe_le_bValue (hacc g (by omega)) _).trans (τ.le_argmax _ hleaf))
  have ha_depth : (pick τ b (state P k H τ b (j + g))).1 = g :=
    (mem_leaves.1 (τ.argmax_mem ⟨_, hleaf⟩ (b (state P k H τ b (j + g)).evals))).1.trans hlev
  by_cases hact : Acts τ b (state P k H τ b (j + g))
  · exact ⟨g, by omega, hact, by omega, by omega, by rw [ha_depth]; exact hfo⟩
  · -- The leaf is skipped, so `v_max` is the b-value of an earlier action of the sweep.
    have hlt : b (state P k H τ b (j + g)).evals (pick τ b (state P k H τ b (j + g))) <
        (state P k H τ b (j + g)).vmax :=
      lt_of_not_ge fun hge ↦ hact ⟨by omega, ⟨_, hleaf⟩, hge⟩
    rcases vmax_sweep P k H τ b hj hv g (by omega) with h0 | ⟨l, hl, hal, hvl⟩
    · rw [h0] at hlt
      exact absurd hlt (not_lt.2 (bValue_nonneg _ _ _ _ _ _ _))
    · have hld : (pick τ b (state P k H τ b (j + l))).1 = l :=
        (mem_leaves.1 (pick_mem_leaves hal)).1.trans
          (state_add_of_level_eq_zero P k H τ b hj l (by omega)).1
      have hl1 : l ≠ 0 := by
        rintro rfl
        simpa [hj, leaves_zero_eq_empty hroot] using hal.2.1
      refine ⟨l, by omega, hal, by omega, by omega, ?_⟩
      rw [hld, ← hvl]
      exact (EReal.coe_le_coe_iff.2 (by linarith [hw_anti hl.le])).trans (hfo.trans hlt.le)

open Classical in
/- For every `m` such that at most `m` nodes of depth at most `H - 1` share a center, and every
step `j`, `k` times the number of the centers of the nodes of depths `1, …, H` of the tree after
`j` steps is at most `K m` times the number of all the evaluations made in these `j` steps, the
root's included. -/
theorem card_points_le (b : List (Node K) → Node K → EReal) {m : ℕ}
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m) (j : ℕ) :
    k * (((state P k H τ b j).tree.filter fun a ↦ 1 ≤ a.1 ∧ a.1 ≤ H).image (point P)).card ≤
      K * m * (state P k H τ b j).evals.length := by
  set T := (state P k H τ b j).tree with hT
  set ev := (state P k H τ b j).evals with hev
  set L1 := T.filter fun a ↦ 1 ≤ a.1 ∧ a.1 ≤ H with hL1
  set Ex := (nodesUpTo K (H - 1)).filter fun a ↦ ∃ c, a.child c ∈ T with hEx
  set Q := Ex.image (point P) with hQ
  -- The nodes of depths `1, …, H` are children of nodes of `Ex`.
  have h1 : L1.card ≤ K * Ex.card := by
    have hsub : L1 ⊆ Ex.biUnion fun a ↦ univ.image a.child := by
      intro a ha
      obtain ⟨haT, ha1, haH⟩ := mem_filter.1 ha
      have h0 : a ≠ Node.root := fun he ↦ by rw [he] at ha1; exact absurd ha1 (by simp [Node.root])
      grind [Node.child, nodesUpTo, exists_child_eq]
    rw [mul_comm]
    exact (card_le_card hsub).trans
      (card_biUnion_le_card_mul _ _ _ fun a _ ↦ card_image_le.trans (by simp))
  -- At most `m` nodes of `Ex` share a center.
  have h2 : Ex.card ≤ m * Q.card :=
    card_le_mul_card_image Ex m fun x _ ↦
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hm x)
  -- Each point of `Q` has at least `k` evaluations.
  have h3 : k * Q.card ≤ ev.length := by
    have hdisj : (Q : Set X).PairwiseDisjoint (evalsAt P ev) := fun x _ x' _ hxx' ↦
      disjoint_left.2 fun i hi hi' ↦ hxx' ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
    calc k * Q.card = Q.card • k := by rw [smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Q, (evalsAt P ev x).card := card_nsmul_le_sum _ _ _ fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
          obtain ⟨c, hc⟩ := (mem_filter.1 ha).2
          exact le_count_of_child_mem P k H τ b hc
      _ = (Q.biUnion (evalsAt P ev)).card := (card_biUnion hdisj).symm
      _ ≤ ev.length := (card_le_univ _).trans (by simp)
  calc k * (L1.image (point P)).card ≤ k * L1.card := Nat.mul_le_mul_left _ card_image_le
    _ ≤ k * (K * (m * Q.card)) := Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = K * m * (k * Q.card) := by ring
    _ ≤ K * m * ev.length := Nat.mul_le_mul_left _ h3

open Classical in
/- Let `w` bound the diameters of the cells for a semi-metric `ℓ` (`BoundsDiameters`), and let
`k ≥ 1`, `log (n k / δ) > 0` and `ε ≤ w h`. If the estimates are accurate for `f` at every step
before the step `j`, then the number of good actions (`IsGood`) before the step `j` is at most `k`
times the number of the nodes `(l, i)` with `1 ≤ l ≤ h` and `f x* ≤ f (x_{l,i}) + 3 w l`, plus the
number of the centers of the nodes of depths `1, …, H` of the tree at the step `j` times
`max ⌈log (n k / δ) / (2 w(h)²)⌉ 1`. -/
theorem card_isGood_le {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X} {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) (hk : 1 ≤ k) (hL : 0 < Real.log (n * k / δ)) {h : ℕ}
    (heps : eps k n δ ≤ w h) {j : ℕ}
    (hacc : ∀ i < j, Accurate P k n δ f y (state P k H τ (bValue P k n δ y) i).evals) :
    ((range j).filter (IsGood P k H τ (bValue P k n δ y) f xstar w h)).card ≤
      k * ((Icc 1 h).sigma fun l ↦
        univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + 3 * w l).card +
      (((state P k H τ (bValue P k n δ y) j).tree.filter fun a ↦ 1 ≤ a.1 ∧ a.1 ≤ H).image
        (point P)).card * max ⌈Real.log (n * k / δ) / (2 * w h ^ 2)⌉₊ 1 := by
  set b := bValue P k n δ y with hb
  set N : Finset (Node K) := (Icc 1 h).sigma fun l ↦
    univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + 3 * w l with hN
  set Q := ((state P k H τ b j).tree.filter fun a ↦ 1 ≤ a.1 ∧ a.1 ≤ H).image (point P) with hQ
  set M := max ⌈Real.log (n * k / δ) / (2 * w h ^ 2)⌉₊ 1 with hM
  set S := (range j).filter (IsGood P k H τ b f xstar w h) with hS
  -- The count at the center of the leaf taken at the step `i`, before the step.
  set c : ℕ → ℕ := fun i ↦
    count P (state P k H τ b i).evals (point P (pick τ b (state P k H τ b i))) with hc
  have hw_anti : Antitone w := antitone_nat_of_succ_le hw.2.1
  -- A good action on a leaf whose center has `u ≥ 1` evaluations: `f x* - w l ≤ f + 2 width u`.
  have hgood_le : ∀ i ∈ S, c i ≠ 0 → f xstar - w (pick τ b (state P k H τ b i)).1 ≤
      f (point P (pick τ b (state P k H τ b i))) + 2 * width k n δ (c i) := by
    intro i hi hci
    obtain ⟨hir, hg⟩ := mem_filter.1 hi
    exact EReal.coe_le_coe_iff.1 (hg.2.2.2.trans (bValue_le (hacc i (mem_range.1 hir)) hci))
  have memN : ∀ i ∈ S, f xstar ≤ f (point P (pick τ b (state P k H τ b i))) +
      3 * w (pick τ b (state P k H τ b i)).1 → pick τ b (state P k H τ b i) ∈ N := by
    intro i hi hle
    have hg := (mem_filter.1 hi).2
    exact mem_sigma.2 ⟨mem_Icc.2 ⟨hg.2.1, hg.2.2.1⟩, mem_filter.2 ⟨mem_univ _, hle⟩⟩
  have hsplit1 := card_filter_add_card_filter_not (s := S) (fun i ↦ c i < k)
  have hsplit2 := card_filter_add_card_filter_not (s := S.filter fun i ↦ c i < k)
    (fun i ↦ c i ≠ 0 ∧ pick τ b (state P k H τ b i) ∈ N)
  have hact : ∀ i ∈ S, Acts τ b (state P k H τ b i) := fun _ hi ↦ (mem_filter.1 hi).2.1
  -- The expansions: the leaves expanded are distinct nodes of `N`.
  have hexp : (S.filter fun i ↦ ¬ c i < k).card ≤ N.card := by
    refine card_le_card_of_injOn (fun i ↦ pick τ b (state P k H τ b i)) ?_ ?_
    · intro i hi
      obtain ⟨hiS, hck⟩ := mem_filter.1 hi
      have hck : k ≤ c i := not_lt.1 hck
      obtain ⟨hir, hg⟩ := mem_filter.1 hiS
      have hle := hgood_le i hiS (by omega)
      have hwl : width k n δ (c i) ≤ w (pick τ b (state P k H τ b i)).1 :=
        (width_le_eps hL.le hk hck).trans (heps.trans (hw_anti hg.2.2.1))
      exact memN i hiS (by linarith)
    · have hlt : ∀ i₁ ∈ S, ∀ i₂ ∈ S, ¬ c i₁ < k →
          pick τ b (state P k H τ b i₁) = pick τ b (state P k H τ b i₂) → ¬ i₁ < i₂ :=
        fun i₁ h₁ i₂ h₂ hc he hlt ↦
          (mem_leaves.1 (pick_mem_leaves (hact _ h₂))).2.2 ⟨0, P.branching_pos⟩ (he ▸
            child_mem_of_expand P k H τ b hlt (hact _ h₁) (not_lt.1 hc) _)
      intro i₁ hi₁ i₂ hi₂ he
      obtain ⟨h1S, h1k⟩ := mem_filter.1 (mem_coe.1 hi₁)
      obtain ⟨h2S, h2k⟩ := mem_filter.1 (mem_coe.1 hi₂)
      exact le_antisymm (not_lt.1 (hlt _ h2S _ h1S h2k he.symm)) (not_lt.1 (hlt _ h1S _ h2S h1k he))
  -- Two evaluations of the same center have different counts before them.
  have hinj : ∀ i₁ ∈ S.filter (fun i ↦ c i < k), ∀ i₂ ∈ S.filter (fun i ↦ c i < k),
      point P (pick τ b (state P k H τ b i₁)) = point P (pick τ b (state P k H τ b i₂)) →
      c i₁ = c i₂ → i₁ = i₂ := by
    grind [count_lt_of_eval]
  -- The evaluations of near-optimal leaves with `1 ≤ u ≤ k - 1` evaluations.
  have hnear : ((S.filter fun i ↦ c i < k).filter
      fun i ↦ c i ≠ 0 ∧ pick τ b (state P k H τ b i) ∈ N).card ≤ N.card * (k - 1) := by
    refine (card_le_card_of_injOn (t := N ×ˢ Icc 1 (k - 1))
      (fun i ↦ (pick τ b (state P k H τ b i), c i)) (fun i hi ↦ ?_)
      fun i₁ hi₁ i₂ hi₂ he ↦ ?_).trans (by simp)
    all_goals grind
  -- The other evaluations: the center is one of `Q`, and the count is less than `M`.
  have hother : ((S.filter fun i ↦ c i < k).filter
      fun i ↦ ¬ (c i ≠ 0 ∧ pick τ b (state P k H τ b i) ∈ N)).card ≤ Q.card * M := by
    refine (card_le_card_of_injOn (t := Q ×ˢ range M)
      (fun i ↦ (point P (pick τ b (state P k H τ b i)), c i)) (fun i hi ↦ ?_)
      fun i₁ hi₁ i₂ hi₂ he ↦ by grind).trans (by simp)
    obtain ⟨hi1, hnn⟩ := mem_filter.1 hi
    obtain ⟨hiS, hlt⟩ := mem_filter.1 hi1
    obtain ⟨hir, hg⟩ := mem_filter.1 hiS
    have hleaf := mem_leaves.1 (pick_mem_leaves hg.1)
    refine mem_product.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨tree_mono P k H τ b
      (mem_range.1 hir).le (mem_coe.1 hleaf.2.1), hg.2.1, ?_⟩), mem_range.2 (?_ : c i < M)⟩
    · exact hleaf.1.le.trans (hg.1.1.trans (top_le_state P k H τ b i))
    · by_cases hc0 : c i = 0
      · rw [hc0]
        exact zero_lt_one.trans_le (le_max_right _ _)
      · have hfar : f (point P (pick τ b (state P k H τ b i))) +
            3 * w (pick τ b (state P k H τ b i)).1 < f xstar :=
          lt_of_not_ge fun hle ↦ hnn ⟨hc0, memN i hiS hle⟩
        have hwl : w h < width k n δ (c i) := by
          linarith [hw_anti hg.2.2.1, hgood_le i hiS hc0]
        exact (Nat.lt_ceil.2 (lt_of_lt_width (hw.1 h) (Nat.pos_of_ne_zero hc0) hwl)).trans_le
          (le_max_left _ _)
  have hkk : N.card * (k - 1) + N.card = k * N.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk, mul_comm]
  linarith

end Good

/-! ### The depth reached along an optimal branch -/

open Classical in
/- A run of StoSOO has maximal depth `H ≥ 1`: for `H = 0` the only node of depth at most `H` is
the root, so `centersUpTo P 0` has at most one point, and the budget `n ≤ k` would contradict
`k + 1 ≤ n`. -/
theorem IsRun.one_le_maxDepth {P : HierarchicalPartition X K} {k H n : ℕ} {δ : ℝ}
    {τ : TieRule K} {y : ℕ → I} {acts : List (Action K)} {x : X}
    (hrun : IsRun P k H n δ τ y acts x) : 1 ≤ H := by
  obtain ⟨-, hkn, hnk, -⟩ := isRun_iff.1 hrun
  by_contra h0
  obtain rfl : H = 0 := by omega
  have hc : (centersUpTo P 0).card ≤ 1 := by
    unfold centersUpTo
    exact card_image_le.trans (by simp [nodesUpTo])
  have := Nat.mul_le_mul_left k hc
  omega

open Classical in
/-- **Depth reached by StoSOO along an optimal branch.** Let `(X_{h,i}, x_{h,i})` be a hierarchical
partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on `X`, and let
`f : X → ℝ` be locally smooth around a maximizer `x* ∈ X` with respect to `ℓ`: `f x ≤ f x*` and
`f x* - f x ≤ ℓ x x*` for every `x ∈ X`. Let `f* = f x*`, and let `w` bound the diameters of the
cells (`BoundsDiameters`). Let `k`, `H`, `n` and `m` be integers with `4 K H m ≤ k`, such that
at most `m` nodes of depth at most `H - 1` have the same center, and let `δ` be a real number.
Consider a run of StoSOO (`IsRun`) with `k` evaluations of a point before its node is expanded,
maximal depth `H`, budget `n`, confidence level `δ`, a rule to break ties and rewards `(y_j)`, and
let `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Assume that after every step of StoSOO with
these parameters, rule and rewards that has made at most `n` evaluations, the estimates are
accurate for `f` (`Accurate`): at every point `x` evaluated `u ≥ 1` times, the average of the
rewards differs from `f x` by at most `(log (n k / δ) / (2 u)) ^ (1/2)`. For `l ≥ 1` let
`I_l = {i : 0 ≤ i ≤ K ^ l - 1, f (x_{l,i}) + 3 w l ≥ f*}`. Let `h` be an integer with `0 ≤ h ≤ H`
and `2 ε (K H m) ^ (1/2) ≤ w h`, and `t ≤ n` an integer with
`t > 2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|`. Then after some step at which fewer than `t` evaluations
have been made, the tree has an expanded node whose cell contains `x*` and whose depth is at least
`h`. The powers `1/2` are real powers.

The sources' statement is corrected here. The 2013 paper's Lemma 2 (p. 23) reads: "Let depth h ∈ {0,
h_max} be any depth and: t_h ≝ (k + 1)h_max(|I^ε_0| + |I^ε_1| + · · · + |I^ε_h|). After we evaluated
at least t ≥ t_h nodes, then in the event ξ, the depth h*_t of the deepest node in the optimal
branch is at least h, i.e., h*_t ≥ h.", with "I^ε_h ≝ {nodes ◦[h, i] such that f(x_{h,i}) + w(h) +
2ε ≥ f*}" (Definition 2, p. 23). The monograph (HAL version hal-00747575v5, Section 4.2.1) reduces
StoSOO to an "ε-optimistic" SOO whose evaluations are the expansions, since "The sampling budget
(the number of nodes that are expanded) is now at least m = n/k" (pp. 78–79), and applies to it its
Lemma 4.4 (p. 79), which reads: "For any depth 0 ≤ h ≤ h_max(t), whenever t ≥ h_max(t)(|I^ε_0| +
|I^ε_1| + · · · + |I^ε_h|), we have h*_t ≥ h.", with "I^ε_h ≝ {nodes (h, i) such that f(x_{h,i}) +
δ(h) + ε ≥ f*}" and "(proof not reproduced)". The 2013 lemma and the monograph's reduction fail for
StoSOO; Lemma 4.4 concerns the ε-optimistic SOO, and the example below does not refute it there. On
`[0, 1)` with the `4`-adic partition and the midpoints as centers, `ℓ x y = 4 |x - y|`,
`f x = max 0 (1 - 4 |x - 1/8|)`, `w l = 4 ^ (1 - l) / 2`, rewards equal to the values of `f` at the
evaluated points (so that the estimates are exact), `k = 200`, `H = h_max = 1`, `δ = 0.1` and the
budget `n = 402`, we have `ε ≈ 0.18`, `|I^ε_0| = |I^ε_1| = 1` and `t_1 = 402`, but a simulation of
the run shows that it makes its `402` evaluations, and a single expansion, fewer than `n / k`,
without expanding the node of depth `1` that contains `x* = 1/8`; a run of budget `416` expands it.
The proof of the 2013 lemma (p. 23) counts traversals: "Each traversal of the tree in the StoSOO
algorithm selects one of these nodes for evaluation. Since k evaluations are required before the
expansion, after (k + 1)|I^ε_{h'+1}| traversals, ◦[h' + 1, i*] must have been expanded. To guarantee
this many traversals, we need (k + 1)h_max|I^ε_{h'+1}| evaluations", where `k + 1` counts the `k`
evaluations and the expansion of a node. A traversal can instead evaluate a node outside the
expansion set: a node not yet evaluated, whose b-value is `+∞`, or one whose width is still large.
The monograph's estimate of at least `n / k` expansions leaves out the same evaluations, those that
no expansion follows. Here the count is `2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|`, with `I_l` defined
with `3 w l`, which contains `I^ε_l` when `ε ≤ w l`; the depth is the constant `H`, as in StoSOO
here; and the two hypotheses `4 K H m ≤ k` and `2 ε (K H m) ^ (1/2) ≤ w h` bound the evaluations
that are not followed by an expansion. The integer `m` accounts for nodes that share their center,
such as a child with the center of its parent; `m = 1` when the centers of the nodes of depth at
most `H - 1` are
distinct.

In Lean, `hf` is the local smoothness around `x*`, `hm` says that for every `x` at most `m` nodes
`a` of `nodesUpTo K (H - 1)` have `point P a = x`, and `hacc` is the accuracy of the estimates
after every step `j` of StoSOO, whose state is `state P k H τ (bValue P k n δ y) j`, with at most
`n` evaluations. `I_l` is the finite set of the indices `i : Fin (K ^ l)` with
`f x* ≤ f (P.center l i) + 3 * w l`, and the conclusion reads: some step `j` has fewer than `t`
evaluations and an expanded node `a` of its tree with `x* ∈ P.cell a.1 a.2` and `h ≤ a.1`. As
`t ≤ n`, that step comes before the last evaluation of the run. With `h*_t` the largest depth of
an expanded node whose cell contains `x*` after `t` evaluations, the conclusion gives `h*_t ≥ h`,
the form in which the sources state it. A run has `H ≥ 1` (`IsRun.one_le_maxDepth`): for `H = 0`
there is a single center, and the budget `n ≤ k` would contradict `k + 1 ≤ n`. -/
theorem IsRun.exists_expanded_mem_cell_le_fst {P : HierarchicalPartition X K} {ℓ : SemiMetric X}
    {f : X → ℝ} {xstar : X} (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {k H n m : ℕ} {δ : ℝ} {τ : TieRule K} {y : ℕ → I}
    {acts : List (Action K)} {xr : X} (hrun : IsRun P k H n δ τ y acts xr)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k)
    (hacc : ∀ j, (state P k H τ (bValue P k n δ y) j).evals.length ≤ n →
      Accurate P k n δ f y (state P k H τ (bValue P k n δ y) j).evals)
    {h t : ℕ} (hh : h ≤ H) (hwh : 2 * eps k n δ * Real.rpow (K * H * m) (1 / 2) ≤ w h)
    (htn : t ≤ n)
    (ht : 2 * (k + H) + 2 * k * H * ∑ l ∈ Icc 1 h,
      (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + 3 * w l).card < t) :
    ∃ j, (state P k H τ (bValue P k n δ y) j).evals.length < t ∧
      ∃ a ∈ expanded (state P k H τ (bValue P k n δ y) j).tree,
        xstar ∈ P.cell a.1 a.2 ∧ h ≤ a.1 := by
  have hH := hrun.one_le_maxDepth
  obtain ⟨hk1, hkn, -, hδ0, -, L, hL, -⟩ := isRun_iff.1 hrun
  set b := bValue P k n δ y with hb
  set E : ℕ → ℕ := fun j ↦ (state P k H τ b j).evals.length with hE
  set sw := rootSweep P k H τ b with hσ
  set G : ℕ → ℕ := fun j ↦ ((range j).filter (IsGood P k H τ b f xstar w h)).card with hG
  have hK : 0 < K := P.branching_pos
  have hm1 : 1 ≤ m := by
    refine le_trans ?_ (hm (point P Node.root))
    exact card_pos.2 ⟨Node.root, mem_filter.2 ⟨mem_nodesUpTo.2 (by simp [Node.root]), rfl⟩⟩
  have hlog : 0 < Real.log (n * k / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : δ < 1 := (isRun_iff.1 hrun).2.2.2.2.1
    have h3 : (2 : ℝ) * 1 ≤ n * k := mul_le_mul h2 h1 zero_le_one (by positivity)
    linarith
  rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow] at hwh
  have hsq1 : 1 ≤ √((K : ℝ) * H * m) := Real.one_le_sqrt.2 (by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hK hH) hm1 : 1 ≤ K * H * m))
  have heps0 : 0 ≤ eps k n δ := width_nonneg _ _ _ _
  have heps : eps k n δ ≤ w h := by linarith [mul_le_mul_of_nonneg_left hsq1 heps0]
  by_contra hcon
  push Not at hcon
  -- The node of depth `h` along the branch of `x*` is not expanded before `t` evaluations.
  have hno : ∀ j, E j < t → ∀ c, (nodeOf P xstar h).child c ∉ (state P k H τ b j).tree := by
    intro j hj c hc
    refine lt_irrefl h (hcon j hj _ ?_ (mem_cell_nodeOf P xstar h))
    rw [expanded_eq, mem_filter]
    exact ⟨mem_of_child_mem P k H τ b hc, c, hc⟩
  have hspec := rootSweep_spec P k H n δ τ y hk1
  have hσeepE : ∀ s, E (sw (s + 1)) ≤ E (sw s) + H := fun s ↦ by
    obtain ⟨h1, -, -, -, h5⟩ := hspec s
    exact length_evals_sweep_le P k H τ b h1 (h5 ⟨0, hK⟩)
  have hσ0 : E (sw 0) = k := (state_two_mul_add_two P k H n δ τ y hk1).2.2.2.1
  have ht' : 2 * (k + H) < t := lt_of_le_of_lt (Nat.le_add_right _ _) ht
  -- Every sweep before `t` evaluations has a good action and makes at most `H` evaluations.
  have claim : ∀ s, E (sw s) < t → E (sw s) ≤ k + H * G (sw s) := by
    intro s
    induction s with
    | zero =>
      omega
    | succ s ih =>
      intro hlt
      have hle : sw s ≤ sw (s + 1) := rootSweep_mono P k H τ b (Nat.le_succ s)
      have hmono : E (sw s) ≤ E (sw (s + 1)) := length_evals_mono P k H τ b hle
      have ih' := ih (by omega)
      obtain ⟨h1, h2, h3, -, h5⟩ := hspec s
      have hstep : sw (s + 1) = sw s + (state P k H τ b (sw s)).top + 2 := rfl
      have hacc' : ∀ i ≤ (state P k H τ b (sw s)).top + 1,
          Accurate P k n δ f y (state P k H τ b (sw s + i)).evals := fun i hi ↦
        hacc _ ((length_evals_mono P k H τ b (by omega : sw s + i ≤ sw (s + 1))).trans
          (hlt.le.trans htn))
      obtain ⟨i, hi, hgood⟩ :=
        exists_isGood_sweep hf hw hh h1 h2 h3 (h5 ⟨0, hK⟩) hacc' (hno (sw s) (by omega))
      have hi' : i < (state P k H τ b (sw s)).top + 2 := hi
      have hGlt : G (sw s) < G (sw (s + 1)) := by
        refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (range_mono hle))).2 ?_)
        exact ⟨sw s + i, mem_filter.2 ⟨mem_range.2 (by omega), hgood⟩, by simp⟩
      linarith [hσeepE s, Nat.mul_le_mul_left H hGlt]
  -- The first sweep that starts with at least `t` evaluations.
  have hex : ∃ s, t ≤ E (sw s) := ⟨L, by
    have : E L ≤ E (sw L) := length_evals_mono P k H τ b (le_rootSweep P k H τ b L)
    have hL' : E L = n := hL
    omega⟩
  have hs₀ : t ≤ E (sw (Nat.find hex)) := Nat.find_spec hex
  have hs₀pos : Nat.find hex ≠ 0 := by
    grind
  have hprev : E (sw (Nat.find hex - 1)) < t :=
    not_le.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
  have h1 := claim _ hprev
  have h2 : E (sw (Nat.find hex)) ≤ E (sw (Nat.find hex - 1)) + H := by
    have := hσeepE (Nat.find hex - 1)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hs₀pos)] at this
  set j₀ := sw (Nat.find hex - 1) with hj₀
  have hacc0 : ∀ i < j₀, Accurate P k n δ f y (state P k H τ b i).evals := fun i hi ↦
    hacc i ((length_evals_mono P k H τ b hi.le).trans (hprev.le.trans htn))
  have h3 := card_isGood_le (H := H) (τ := τ) (xstar := xstar) hw hk1 hlog heps hacc0
  have h4 := card_points_le (P := P) (k := k) (H := H) (τ := τ) b hm j₀
  rw [card_sigma] at h3
  -- The arithmetic.
  set NN := ∑ l ∈ Icc 1 h,
    (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + 3 * w l).card with hNN
  set p := (((state P k H τ b j₀).tree.filter fun a ↦ 1 ≤ a.1 ∧ a.1 ≤ H).image
    (point P)).card with hp
  set X₀ := Real.log (n * k / δ) / (2 * w h ^ 2) with hX₀
  set M := max ⌈X₀⌉₊ 1 with hM
  have hwh0 : 0 < w h := hw.1 h
  have hX0 : 0 < X₀ := div_pos hlog (by positivity)
  have hMr : (M : ℝ) ≤ X₀ + 1 := by
    rw [hM, Nat.cast_max, Nat.cast_one]
    exact max_le (Nat.ceil_lt_add_one hX0.le).le (by linarith)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hA : (K : ℝ) * H * m * X₀ ≤ k / 4 := by
    have hsqr := pow_le_pow_left₀ (by positivity) hwh 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), eps, width_eq_sqrt,
      Real.sq_sqrt (by positivity)] at hsqr
    field_simp at hsqr
    rw [hX₀, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hpr : (k : ℝ) * p ≤ K * m * t := by
    exact_mod_cast h4.trans (Nat.mul_le_mul_left _ hprev.le)
  have hkKHm : (4 : ℝ) * K * H * m ≤ k := by exact_mod_cast hk
  have hquarter : ∀ Y : ℝ, 0 ≤ Y → (K : ℝ) * H * m * Y ≤ k / 4 → (H : ℝ) * p * Y ≤ t / 4 :=
    fun Y hY hAY ↦ le_of_mul_le_mul_left (by
      linarith [mul_le_mul_of_nonneg_right hpr (mul_nonneg H.cast_nonneg hY),
        mul_le_mul_of_nonneg_right hAY ht0]) hkr
  have hHM : (H : ℝ) * p * M ≤ t / 2 := by
    linarith [hquarter 1 zero_le_one (by linarith), hquarter X₀ hX0.le hA,
      mul_le_mul_of_nonneg_left hMr (show (0 : ℝ) ≤ H * p by positivity)]
  have hGr : (G j₀ : ℝ) ≤ k * NN + p * M := by exact_mod_cast h3
  have h1r : (E j₀ : ℝ) ≤ k + H * G j₀ := by exact_mod_cast h1
  have h2r : (t : ℝ) ≤ E j₀ + H := by exact_mod_cast hs₀.trans h2
  have htr : 2 * ((k : ℝ) + H) + 2 * k * H * NN < t := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_left hGr (show (0 : ℝ) ≤ H by positivity)]

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
