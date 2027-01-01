/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# The caterpillar maximizes the balance value metaconcept
-/

public section

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

namespace Domains.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept

-- The caterpillar with `k + 1` leaves, drawn with its inner vertices along the left side: the
-- one-vertex tree for `k = 0`, and a root whose children are the caterpillar with `k` leaves and
-- a leaf otherwise. Main's `Digraph.caterpillar` (a digraph on `Fin (2 * n - 1)`) and the
-- `caterpillar` of `LodgepoleHistories` (a `BinaryTree Unit`) live on other tree types, while
-- `balanceValues`, `Swap` and `EqvGen` live on `PlaneTree`; `WantedExt`'s `IsCaterpillar` is on
-- `PlaneTree`, but a proved library cannot import `WantedExt`.
@[nolint docBlame]
def caterpillar : ℕ → PlaneTree Unit
  | 0 => .leaf ()
  | k + 1 => .node (caterpillar k) (.leaf ())

theorem caterpillar_zero : caterpillar 0 = .leaf () := by
  rw [caterpillar]

theorem caterpillar_succ (k : ℕ) : caterpillar (k + 1) = .node (caterpillar k) (.leaf ()) := by
  rw [caterpillar]

theorem leaves_card_caterpillar (k : ℕ) : (caterpillar k).leaves.card = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [caterpillar, PlaneTree.leaves, ih]

theorem balanceValues_caterpillar (k : ℕ) :
    (caterpillar k).balanceValues = Multiset.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (PlaneTree.leaf () : PlaneTree Unit).leaves.card = 1 := rfl
    rw [caterpillar, PlaneTree.balanceValues, ih, leaves_card_caterpillar, h1,
      Multiset.range_succ]
    have hd : Nat.dist (k + 1) 1 = k := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    rw [hd, show (PlaneTree.leaf () : PlaneTree Unit).balanceValues = 0 from rfl, add_zero]

-- A drawing with a single leaf is the one-vertex tree.
private theorem eq_leaf_of_card_eq_one {t : PlaneTree Unit} (h : t.leaves.card = 1) :
    t = .leaf () := by
  cases t with
  | leaf u => rfl
  | node l r =>
    have hl := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l)
    have hr := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r)
    simp only [PlaneTree.leaves, Multiset.card_add] at h
    omega

-- The comparison at a root whose subtrees have `a + 1` and `b + 1` leaves, with `b ≤ a`: the
-- `b` smallest terms and the root's value are bounded by the last `b + 1` terms of the
-- caterpillar's sum.
private theorem root_le_of_le {g : ℕ → ℝ} (hg : Monotone g) {a b : ℕ} (hba : b ≤ a) :
    g (a - b) + (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g i ≤
      ∑ i ∈ Finset.range (a + b + 1), g i := by
  rw [show a + b + 1 = a + (b + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range b, g i ≤ ∑ i ∈ Finset.range b, g (a + i) :=
    Finset.sum_le_sum fun i _ => hg (by omega)
  have h2 : g (a - b) ≤ g (a + b) := hg (by omega)
  linarith

private theorem root_lt_of_le {g : ℕ → ℝ} (hg : StrictMono g) {a b : ℕ} (hb : 1 ≤ b)
    (hba : b ≤ a) :
    g (a - b) + (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g i <
      ∑ i ∈ Finset.range (a + b + 1), g i := by
  rw [show a + b + 1 = a + (b + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range b, g i < ∑ i ∈ Finset.range b, g (a + i) :=
    Finset.sum_lt_sum (fun i _ => hg.monotone (by omega))
      ⟨0, Finset.mem_range.mpr (by omega), hg (by omega)⟩
  have h2 : g (a - b) ≤ g (a + b) := hg.monotone (by omega)
  linarith

private theorem root_le {g : ℕ → ℝ} (hg : Monotone g) (a b : ℕ) :
    g (Nat.dist (a + 1) (b + 1)) + (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g i ≤
      ∑ i ∈ Finset.range (a + b + 1), g i := by
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right (by omega), show a + 1 - (b + 1) = a - b by omega]
    exact root_le_of_le hg h
  · rw [Nat.dist_eq_sub_of_le (by omega), show b + 1 - (a + 1) = b - a by omega,
      show a + b + 1 = b + a + 1 by omega]
    linarith [root_le_of_le hg h]

private theorem root_lt {g : ℕ → ℝ} (hg : StrictMono g) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    g (Nat.dist (a + 1) (b + 1)) + (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g i <
      ∑ i ∈ Finset.range (a + b + 1), g i := by
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right (by omega), show a + 1 - (b + 1) = a - b by omega]
    exact root_lt_of_le hg hb h
  · rw [Nat.dist_eq_sub_of_le (by omega), show b + 1 - (a + 1) = b - a by omega,
      show a + b + 1 = b + a + 1 by omega]
    linarith [root_lt_of_le hg ha h]

-- The sum of `g` over the balance values of a tree with `k + 1` leaves is at most the sum of
-- `g` over `0, …, k - 1`.
private theorem sum_map_balanceValues_le {g : ℕ → ℝ} (hg : Monotone g) :
    ∀ (t : PlaneTree Unit) (k : ℕ), t.leaves.card = k + 1 →
      (t.balanceValues.map g).sum ≤ ∑ i ∈ Finset.range k, g i
  | .leaf _, k, h => by
    have hk : k = 0 := by simp [PlaneTree.leaves] at h; omega
    subst hk
    simp [PlaneTree.balanceValues]
  | .node l r, k, h => by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_one.mpr (Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l))
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_one.mpr (Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r))
    have hk : k = a + b + 1 := by
      simp only [PlaneTree.leaves, Multiset.card_add] at h
      omega
    subst hk
    rw [PlaneTree.balanceValues, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add,
      Multiset.sum_add, ha, hb]
    have hl := sum_map_balanceValues_le hg l a ha
    have hr := sum_map_balanceValues_le hg r b hb
    linarith [root_le hg a b]

-- With `g` strictly increasing, a tree with `k + 1` leaves attaining the bound is the
-- caterpillar, up to exchanges of children.
private theorem eqvGen_caterpillar_of_sum_eq {g : ℕ → ℝ} (hg : StrictMono g) :
    ∀ (t : PlaneTree Unit) (k : ℕ), t.leaves.card = k + 1 →
      (t.balanceValues.map g).sum = ∑ i ∈ Finset.range k, g i →
        Relation.EqvGen PlaneTree.Swap t (caterpillar k)
  | .leaf u, k, h, _ => by
    have hk : k = 0 := by simp [PlaneTree.leaves] at h; omega
    subst hk
    exact .refl _
  | .node l r, k, h, hsum => by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_one.mpr (Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l))
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_one.mpr (Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r))
    have hk : k = a + b + 1 := by
      simp only [PlaneTree.leaves, Multiset.card_add] at h
      omega
    subst hk
    rw [PlaneTree.balanceValues, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add,
      Multiset.sum_add, ha, hb] at hsum
    have hl := sum_map_balanceValues_le hg.monotone l a ha
    have hr := sum_map_balanceValues_le hg.monotone r b hb
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      have hl' : l = .leaf () := eq_leaf_of_card_eq_one ha
      subst hl'
      have hd : Nat.dist (0 + 1) (b + 1) = b := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      rw [hd, show 0 + b + 1 = b + 1 by omega, Finset.sum_range_succ] at hsum
      have hr' : (r.balanceValues.map g).sum = ∑ i ∈ Finset.range b, g i := by
        simp only [PlaneTree.balanceValues, Multiset.map_zero, Multiset.sum_zero] at hsum
        linarith
      have ih := eqvGen_caterpillar_of_sum_eq hg r b hb hr'
      rw [show 0 + b + 1 = b + 1 by omega]
      exact .trans _ _ _ (.rel _ _ (.root _ _)) (PlaneTree.eqvGen_swap_node ih (.refl _))
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      have hr' : r = .leaf () := eq_leaf_of_card_eq_one hb
      subst hr'
      have hd : Nat.dist (a + 1) (0 + 1) = a := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hd, show a + 0 + 1 = a + 1 by omega, Finset.sum_range_succ] at hsum
      have hl' : (l.balanceValues.map g).sum = ∑ i ∈ Finset.range a, g i := by
        simp only [PlaneTree.balanceValues, Multiset.map_zero, Multiset.sum_zero] at hsum
        linarith
      have ih := eqvGen_caterpillar_of_sum_eq hg l a ha hl'
      rw [show a + 0 + 1 = a + 1 by omega]
      exact PlaneTree.eqvGen_swap_node ih (.refl _)
    · have := root_lt hg ha0 hb0
      linarith

/-- **The caterpillar maximizes the balance value metaconcept.** For a rooted binary tree $T$, the
balance value of an inner vertex is the absolute difference of the numbers of leaves below its two
children. For $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$, the balance value metaconcept
$\Phi^{\mathcal B}_f(T)$ is the sum of $f$ over the balance values of the inner vertices of $T$.
For $n \ge 1$, let $\mathcal{BT}^\ast_n$ be the set of rooted binary tree shapes with $n$ leaves,
and let the caterpillar $T^{cat}_n$ be the one-vertex tree for $n = 1$ and, for $n \ge 2$, the tree
with a path of $n - 1$ inner vertices from the root in which each inner vertex has a leaf as a
child and the last one has two leaves as children. Let $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ be
increasing. Then for every $n \ge 1$, $T^{cat}_n$ has $n$ leaves and maximizes
$\Phi^{\mathcal B}_f$ on $\mathcal{BT}^\ast_n$. If $f$ is strictly increasing, it is the unique
maximizer. The statement holds for every function $\Phi$ with
$\Phi(f, T) = \Phi^{\mathcal B}_f(T)$ for all $f$ and $T$; no other property of the balance value
metaconcept is used.

The representation of a tree shape by a drawing, two drawings giving the same shape when they
differ by exchanges of children, of the caterpillar by the drawing with its inner vertices along
the left side, and the indexing by $n - 1$ are introduced here.

Source: as stated on the repository page
[The caterpillar maximizes the balance value metaconcept](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/tree-balance-metaconcepts/bvm-caterpillar-maximizes.md),
which credits [Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, *Metaconcepts of rooted tree
balance* (Lemma 3.4 (p. 21) and Theorem 3.6, part 1 (pp. 24–25))][fischer2025metaconcepts] (not
read; unverified). -/
theorem caterpillar_maximizes_balanceValueMetaconcept (Φ : (ℝ≥0 → ℝ) → PlaneTree Unit → ℝ)
    (hΦ : ∀ (f : ℝ≥0 → ℝ) (t : PlaneTree Unit),
      Φ f t = (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum)
    (f : ℝ≥0 → ℝ) (hf : Monotone f) (k : ℕ) :
    (caterpillar k).leaves.card = k + 1 ∧
      (∀ t : PlaneTree Unit, t.leaves.card = k + 1 → Φ f t ≤ Φ f (caterpillar k)) ∧
      (StrictMono f → ∀ t : PlaneTree Unit, t.leaves.card = k + 1 →
        Φ f t = Φ f (caterpillar k) → Relation.EqvGen PlaneTree.Swap t (caterpillar k)) := by
  refine ⟨leaves_card_caterpillar k, fun t ht => ?_, fun hsf t ht heq => ?_⟩
  · rw [hΦ, hΦ, balanceValues_caterpillar, ← Finset.range_val, ← Finset.sum_eq_multiset_sum]
    exact sum_map_balanceValues_le (hf.comp Nat.mono_cast) t k ht
  · rw [hΦ, hΦ, balanceValues_caterpillar, ← Finset.range_val, ← Finset.sum_eq_multiset_sum]
      at heq
    exact eqvGen_caterpillar_of_sum_eq (hsf.comp Nat.strictMono_cast) t k ht heq

end Domains.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept
