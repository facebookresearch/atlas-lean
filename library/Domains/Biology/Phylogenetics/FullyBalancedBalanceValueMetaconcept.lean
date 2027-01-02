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
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# The fully balanced tree minimizes the balance value metaconcept
-/

public section

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

namespace Domains.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept

-- A drawing has one balance value per inner vertex, one fewer than its leaves.
private theorem card_balanceValues_add_one (t : PlaneTree Unit) :
    t.balanceValues.card + 1 = t.leaves.card := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    simp only [PlaneTree.balanceValues, PlaneTree.leaves, Multiset.card_cons, Multiset.card_add]
    omega

-- At a given depth there is exactly one drawing whose leaves all have that depth.
private theorem existsUnique_allLeavesAtDepth (h : ℕ) :
    ∃! s : PlaneTree Unit, s.AllLeavesAtDepth h := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.rec (.leaf ()) (fun _ s => .node s s) h
  · induction h with
    | zero => exact .leaf ()
    | succ h ih => exact .node ih ih
  · intro t ht
    induction ht with
    | leaf _ => rfl
    | node _ _ ihl ihr => rw [ihl, ihr]

/-- **The fully balanced tree minimizes the balance value metaconcept.** For a rooted binary tree
$T$, the balance value of an inner vertex is the absolute difference of the numbers of leaves below
its two children. For $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$, the balance value metaconcept
$\Phi^{\mathcal B}_f(T)$ is the sum of $f$ over the balance values of the inner vertices of $T$.
For $n \ge 1$, let $\mathcal{BT}^\ast_n$ be the set of rooted binary tree shapes with $n$ leaves.
Let $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ be increasing and let $n = 2^h$ with $h \ge 0$. Then
there is exactly one fully balanced tree $T^{fb}_h$, the binary tree whose $2^h$ leaves all have
depth $h$, depth being measured in edges from the root (the one-vertex tree for $h = 0$), and it
minimizes $\Phi^{\mathcal B}_f$ on $\mathcal{BT}^\ast_n$. If $f$ is strictly increasing, it is the
unique minimizer, and uniqueness holds for drawings, binary trees with their children ordered: any
minimizing drawing with $2^h$ leaves equals it, which is stronger than uniqueness of shapes. The
statement holds for every function $\Phi$ with $\Phi(f, T) = \Phi^{\mathcal B}_f(T)$ for all $f$
and $T$; no other property of the balance value metaconcept is used.

The representation of a tree shape by a drawing, two drawings giving the same shape when they
differ by exchanges of children, is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/tree-balance-metaconcepts/bvm-fully-balanced-minimizes.md`,
which credits [Mareike Fischer, Tom Niklas Hamann and Kristina Wicke, *Metaconcepts of rooted tree
balance* (Theorem 3.6, part 2 (pp. 24–25), using Coronado et al. (2020, Corollary 1) as quoted on
p. 7)][fischer2025metaconcepts] (not read; unverified). -/
theorem fullyBalanced_minimizes_balanceValueMetaconcept (Φ : (ℝ≥0 → ℝ) → PlaneTree Unit → ℝ)
    (hΦ : ∀ (f : ℝ≥0 → ℝ) (t : PlaneTree Unit),
      Φ f t = (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum)
    (f : ℝ≥0 → ℝ) (hf : Monotone f) (h : ℕ) :
    (∃! s : PlaneTree Unit, s.AllLeavesAtDepth h) ∧
      (∀ s t : PlaneTree Unit, s.AllLeavesAtDepth h → t.leaves.card = 2 ^ h →
        Φ f s ≤ Φ f t) ∧
      (StrictMono f → ∀ s t : PlaneTree Unit, s.AllLeavesAtDepth h → t.leaves.card = 2 ^ h →
        Φ f t = Φ f s → t = s) := by
  -- Both sides reduce to sums of `f` over balance values; the fully balanced tree's sum is
  -- `f 0` once per inner vertex, and so is the lower bound for any tree with as many leaves.
  have hcard : ∀ s t : PlaneTree Unit, s.AllLeavesAtDepth h → t.leaves.card = 2 ^ h →
      s.balanceValues.card = t.balanceValues.card := by
    intro s t hs ht
    have := card_balanceValues_add_one s
    have := card_balanceValues_add_one t
    rw [hs.card_leaves] at *
    omega
  have hs_val : ∀ s : PlaneTree Unit, s.AllLeavesAtDepth h →
      Φ f s = (s.balanceValues.map fun _ : ℕ => f ((0 : ℕ) : ℝ≥0)).sum := by
    intro s hs
    rw [hΦ]
    congr 1
    exact Multiset.map_congr rfl fun b hb => by
      rw [Multiset.sum_eq_zero_iff.mp hs.collessIndex_eq_zero b hb]
  have hconst : ∀ t : PlaneTree Unit,
      (t.balanceValues.map fun _ : ℕ => f ((0 : ℕ) : ℝ≥0)).sum =
        t.balanceValues.card • f ((0 : ℕ) : ℝ≥0) := by
    intro t
    rw [Multiset.map_const', Multiset.sum_replicate]
  refine ⟨existsUnique_allLeavesAtDepth h, fun s t hs ht => ?_, fun hsf s t hs ht heq => ?_⟩
  · rw [hs_val s hs, hconst, hcard s t hs ht, ← hconst, hΦ]
    exact Multiset.sum_map_le_sum_map _ _ fun b _ => hf (Nat.mono_cast (Nat.zero_le b))
  · -- Equality forces every balance value of `t` to be `0`, so `t` is fully balanced.
    have hzero : ∀ b ∈ t.balanceValues, b = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨b, hb, hb0⟩ := hne
      have hlt : (t.balanceValues.map fun _ : ℕ => f ((0 : ℕ) : ℝ≥0)).sum <
          (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum :=
        Multiset.sum_lt_sum (fun b _ => hsf.monotone (Nat.mono_cast (Nat.zero_le b)))
          ⟨b, hb, hsf (Nat.strictMono_cast (Nat.pos_of_ne_zero hb0))⟩
      rw [hconst, ← hcard s t hs ht, ← hconst, ← hs_val s hs, heq.symm, hΦ] at hlt
      exact lt_irrefl _ hlt
    have ht' : t.AllLeavesAtDepth h :=
      PlaneTree.allLeavesAtDepth_iff.mpr ⟨Multiset.sum_eq_zero_iff.mpr hzero, ht⟩
    exact (existsUnique_allLeavesAtDepth h).unique ht' hs

end Domains.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept
