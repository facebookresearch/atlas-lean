/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.ExplorationTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Deterministic optimistic optimization (DOO)

DOO maximizes a function `f : X → ℝ` with a hierarchical partition `P` of `X` and a function
`δ : ℕ → ℝ`. The b-value of a node `(h, i)` is `f (P.center h i) + δ h`. With budget `n`, DOO
builds exploration trees `T₀ ⊆ T₁ ⊆ ⋯ ⊆ Tₙ`, `T₀ = {(0, 0)}`, each obtained from the previous one by
expanding a leaf of largest b-value, and returns the center of a node of `Tₙ` with the largest
value of `f`.

## Main definitions

* `HierarchicalPartition.bValue P f δ n`: the b-value `f (P.center h i) + δ h` of `n = (h, i)`.
* `expansionTrees e t`: the tree obtained from `{(0, 0)}` by expanding the nodes `e 0`, …,
  `e (t - 1)` in turn.
* `HierarchicalPartition.IsDOORun P f δ n e r`: the nodes `e 0`, …, `e (n - 1)` expanded and the
  node `r` returned follow the rules of DOO with budget `n`.

## Main statements

* `HierarchicalPartition.IsDOORun.isExplorationTreeAfter`: in a run, each `T_t`, `t ≤ n`, is an
  exploration tree after `t` expansions.
* `HierarchicalPartition.exists_isDOORun`: every budget has a run.

## Implementation notes

A run is given by its expanded nodes `e : ℕ → Node K`, which determine the trees
(`expansionTrees`), and its returned node `r`; the returned point is `P.center r.1 r.2`. Only
`e 0`, …, `e (n - 1)` matter for a run with budget `n`. Ties are arbitrary, so a run is a
predicate, and results on DOO hold for every run. `expansionTrees` does not depend on DOO, and
other algorithms on exploration trees use it.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1
  and Figure 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.3 and Figure 3.6.
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

/- The trees built by expanding the nodes `e 0, e 1, …` in turn from `{(0, 0)}`:
`expansionTrees e 0 = {(0, 0)}` and
`expansionTrees e (t + 1) = expand (expansionTrees e t) (e t)`. -/
def expansionTrees (e : ℕ → Node K) : ℕ → Set (Node K)
  | 0 => {Node.root}
  | t + 1 => expand (expansionTrees e t) (e t)

@[simp]
theorem expansionTrees_zero (e : ℕ → Node K) : expansionTrees e 0 = {Node.root} := rfl

theorem expansionTrees_succ (e : ℕ → Node K) (t : ℕ) :
    expansionTrees e (t + 1) = expand (expansionTrees e t) (e t) := rfl

theorem expansionTrees_subset_succ (e : ℕ → Node K) (t : ℕ) :
    expansionTrees e t ⊆ expansionTrees e (t + 1) :=
  Set.subset_union_left

theorem expansionTrees_mono (e : ℕ → Node K) : Monotone (expansionTrees e) :=
  monotone_nat_of_le_succ (expansionTrees_subset_succ e)

theorem root_mem_expansionTrees (e : ℕ → Node K) (t : ℕ) : Node.root ∈ expansionTrees e t :=
  expansionTrees_mono e (Nat.zero_le t) (mem_singleton _)

/- The tree `expansionTrees e t` depends only on `e 0`, …, `e (t - 1)`. -/
theorem expansionTrees_congr {e e' : ℕ → Node K} {t : ℕ} (h : ∀ s < t, e s = e' s) :
    expansionTrees e t = expansionTrees e' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [expansionTrees_succ, expansionTrees_succ, ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs),
      h t (Nat.lt_succ_self t)]

/- If each `e s`, `s < t`, is a leaf of `expansionTrees e s`, then `expansionTrees e t` is an
exploration tree after `t` expansions. -/
theorem isExplorationTreeAfter_expansionTrees {e : ℕ → Node K} {t : ℕ}
    (h : ∀ s < t, IsLeaf (expansionTrees e s) (e s)) :
    IsExplorationTreeAfter t (expansionTrees e t) := by
  induction t with
  | zero => exact .root
  | succ t ih =>
    exact .expand (ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)) (h t (Nat.lt_succ_self t))

namespace HierarchicalPartition

/- A node lies in the tree `expansionTrees e s` iff it is the root or a child of one of
`e 0, …, e (s - 1)`. -/
theorem mem_expansionTrees {e : ℕ → Node K} {s : ℕ} {m : Node K} :
    m ∈ expansionTrees e s ↔ m = Node.root ∨ ∃ s' < s, ∃ k, (e s').child k = m := by
  induction s with
  | zero => simp [expansionTrees_zero]
  | succ s ih =>
    rw [expansionTrees_succ, mem_expand, ih]
    constructor
    · rintro ((h | ⟨s', hs', k, hk⟩) | ⟨k, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s', by omega, k, hk⟩
      · exact Or.inr ⟨s, by omega, k, hk⟩
    · rintro (h | ⟨s', hs', k, hk⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with hs' | rfl
        · exact Or.inl (Or.inr ⟨s', hs', k, hk⟩)
        · exact Or.inr ⟨k, hk⟩

/- For `0 < K`, a node is a leaf of `expansionTrees e s` iff it lies in it and is none of
`e 0, …, e (s - 1)`. -/
theorem isLeaf_expansionTrees_iff {e : ℕ → Node K} (hK : 0 < K) {s : ℕ} {m : Node K} :
    IsLeaf (expansionTrees e s) m ↔ m ∈ expansionTrees e s ∧ ∀ s' < s, e s' ≠ m := by
  constructor
  · rintro ⟨hm, hleaf⟩
    refine ⟨hm, fun s' hs' he ↦ hleaf ⟨0, hK⟩ ?_⟩
    rw [← he]
    exact expansionTrees_mono e (Nat.succ_le_of_lt hs') (child_mem_expand _ _ _)
  · rintro ⟨hm, hne⟩
    refine ⟨hm, fun k hk ↦ ?_⟩
    rcases mem_expansionTrees.1 hk with h | ⟨s', hs', k', hk'⟩
    · exact Node.child_ne_root _ _ h
    · exact hne s' hs' (Node.child_inj.1 hk').1

variable (P : HierarchicalPartition X K)

/-- **B-value of a node for DOO.** For a hierarchical partition `P` of `X` with branching factor
`K`, a function `f : X → ℝ` and a function `δ : ℕ → ℝ`, the b-value of a node `n = (h, i)` for
`f` and `δ` is `b_{h,i} = f (P.center h i) + δ h`, the value of `f` at the center of the cell of
`n` plus `δ` at its depth. -/
def bValue (f : X → ℝ) (δ : ℕ → ℝ) (n : Node K) : ℝ := f (P.center n.1 n.2) + δ n.1

/-- **Deterministic optimistic optimization (DOO).** For a hierarchical partition `P` of `X` with
branching factor `K`, a function `f : X → ℝ` and a function `δ : ℕ → ℝ`, a run of DOO for `f` and
`δ` with budget `n : ℕ` is a sequence of exploration trees `T₀, T₁, …, Tₙ` and a point `x(n)` of
`X` such that

1. `T₀ = {(0, 0)}`;
2. for `t = 1, …, n`, `T_t` is obtained from `T_{t-1}` by expanding a leaf of `T_{t-1}` whose
   b-value `P.bValue f δ` is the largest among the leaves of `T_{t-1}`;
3. `x(n) = P.center h i` for a node `(h, i) ∈ Tₙ` whose value `f (P.center h i)` is the largest
   among the nodes of `Tₙ`.

DOO returns the point `x(n)`. Ties are broken arbitrarily: a run is any sequence of trees and
point that follow these rules, and the results on DOO hold for every run.

`IsDOORun P f δ n e r`: the nodes `e 0`, …, `e (n - 1)` and the node `r` give a run. The trees are
`T_t = expansionTrees e t`, so that `T₀ = {(0, 0)}` and `T_{t+1} = expand T_t (e t)`: for `t < n`,
`e t` is a leaf of `T_t` of largest b-value among the leaves of `T_t`. The node `r ∈ Tₙ` has the
largest value `f (P.center r.1 r.2)` among the nodes of `Tₙ`, and `x(n) = P.center r.1 r.2`. Each
`T_t` with `t ≤ n` is then an exploration tree after `t` expansions (`isExplorationTreeAfter`). -/
def IsDOORun (f : X → ℝ) (δ : ℕ → ℝ) (n : ℕ) (e : ℕ → Node K) (r : Node K) : Prop :=
  (∀ t < n, IsLeaf (expansionTrees e t) (e t) ∧
    ∀ m, IsLeaf (expansionTrees e t) m → P.bValue f δ m ≤ P.bValue f δ (e t)) ∧
  r ∈ expansionTrees e n ∧ ∀ m ∈ expansionTrees e n, f (P.center m.1 m.2) ≤ f (P.center r.1 r.2)

variable {P} {f : X → ℝ} {δ : ℕ → ℝ} {n : ℕ} {e : ℕ → Node K} {r : Node K}

theorem IsDOORun.isLeaf (h : P.IsDOORun f δ n e r) {t : ℕ} (ht : t < n) :
    IsLeaf (expansionTrees e t) (e t) :=
  (h.1 t ht).1

theorem IsDOORun.bValue_le (h : P.IsDOORun f δ n e r) {t : ℕ} (ht : t < n) {m : Node K}
    (hm : IsLeaf (expansionTrees e t) m) : P.bValue f δ m ≤ P.bValue f δ (e t) :=
  (h.1 t ht).2 m hm

theorem IsDOORun.isExplorationTreeAfter (h : P.IsDOORun f δ n e r) {t : ℕ} (ht : t ≤ n) :
    IsExplorationTreeAfter t (expansionTrees e t) :=
  isExplorationTreeAfter_expansionTrees fun _ hs ↦ h.isLeaf (hs.trans_le ht)

/- An exploration tree has a leaf of largest b-value. -/
theorem exists_isLeaf_bValue_le (P : HierarchicalPartition X K) (f : X → ℝ) (δ : ℕ → ℝ)
    {T : Set (Node K)} {t : ℕ} (hT : IsExplorationTreeAfter t T) :
    ∃ m, IsLeaf T m ∧ ∀ m', IsLeaf T m' → P.bValue f δ m' ≤ P.bValue f δ m := by
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {m | IsLeaf T m} (P.bValue f δ)
    (hT.finite.subset fun _ hm ↦ hm.1) hT.exists_isLeaf
  exact ⟨m, hm, fun m' hm' ↦ hmax m' hm'⟩

/- For every budget `n`, there are nodes `e 0`, …, `e (n - 1)` that DOO may expand. -/
private theorem exists_expansions (P : HierarchicalPartition X K) (f : X → ℝ) (δ : ℕ → ℝ)
    (n : ℕ) : ∃ e : ℕ → Node K, ∀ t < n, IsLeaf (expansionTrees e t) (e t) ∧
      ∀ m, IsLeaf (expansionTrees e t) m → P.bValue f δ m ≤ P.bValue f δ (e t) := by
  induction n with
  | zero => exact ⟨fun _ ↦ Node.root, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨m, hm, hmax⟩ := exists_isLeaf_bValue_le P f δ
      (isExplorationTreeAfter_expansionTrees fun s hs ↦ (he s hs).1)
    refine ⟨Function.update e n m, fun t ht ↦ ?_⟩
    have htrees : expansionTrees (Function.update e n m) t = expansionTrees e t :=
      expansionTrees_congr fun s hs ↦ Function.update_of_ne (by omega) _ _
    rw [htrees]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · rw [Function.update_of_ne (by omega)]
      exact he t ht
    · rw [Function.update_self]
      exact ⟨hm, hmax⟩

/- Every budget has a run of DOO. -/
theorem exists_isDOORun (P : HierarchicalPartition X K) (f : X → ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    ∃ e r, P.IsDOORun f δ n e r := by
  obtain ⟨e, he⟩ := exists_expansions P f δ n
  have hT := isExplorationTreeAfter_expansionTrees fun s (hs : s < n) ↦ (he s hs).1
  obtain ⟨r, hr, hmax⟩ := Set.exists_max_image (expansionTrees e n) (fun m ↦ f (P.center m.1 m.2))
    hT.finite hT.nonempty
  exact ⟨e, r, he, hr, hmax⟩

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
