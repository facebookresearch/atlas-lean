/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.Amortized
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeLocality
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Static finger theorem for splay trees

Splaying a binary search tree with $n$ keys successively at keys $x_0, \dots, x_{m-1}$ costs in
total $O(n \log n + m + \sum_j \log(d(f, x_j) + 1))$ for every finger $f$ among the keys, where
$d(f, y)$ is the finger distance (`SplayTree.fingerDist`), with explicit constants.

## Main results

* `SplayTree.static_finger`: the theorem.

## Implementation notes

The weights $w(y) = 1 / (d(f, y) + 1)^2$ are put into `SplayTree.access_sequence_le_weighted`.
On each side of the finger the finger distance is injective, so the total weight is at most
$1 + 2 \sum_{k \ge 1} 1 / (k + 1)^2 \le 3$. Each access then costs at most
$3 \log_2 3 + 6 \log_2 (d(f, x_j) + 1) + 1$, and the potential term is at most
$n (\log_2 3 + 2 \log_2 n)$, as $d(f, y) + 1 \le n$ for keys $y$; the term $n \log_2 3$ is absorbed
into $\log_2 3 \cdot n \log_2 n$ when $n \ge 2$ and into $\log_2 3 \cdot m$ otherwise.

## References

* [D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees* (§2, Theorem 3 and its
  proof, p. 659)][sleator1985self]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

open BinarySearchTree

variable {α : Type*} [LinearOrder α]

-- Finitely many positive natural numbers `k` carry total weight `1 / (k + 1) ^ 2` at most `1`.
private theorem sum_inv_sq_le_one (T : Finset ℕ) (h0 : 0 ∉ T) :
    ∑ k ∈ T, 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  -- Up to `N`, the sum is at most `1 - 1 / (N + 1)`: Mathlib's `sum_Ioc_inv_sq_le_sub` at `k = 1`,
  -- shifted by one.
  have hIcc : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := N + 1) one_ne_zero (by omega)
    have e : Finset.Ioc 1 (N + 1) = (Finset.Icc 1 N).map (addRightEmbedding 1) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]
      constructor
      · intro hi
        exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [e, Finset.sum_map] at h
    simpa [one_div] using h
  set N := T.sup id
  have hsub : T ⊆ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hk), Finset.le_sup (f := id) hk⟩
  calc ∑ k ∈ T, 1 / ((k : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 - 1 / ((N : ℝ) + 1) := hIcc N
    _ ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      linarith

-- The finger distance to a key other than the finger is at least one.
private theorem one_le_fingerDist {s : Finset α} {f y : α} (h : f ≠ y) : 1 ≤ fingerDist s f y := by
  rw [fingerDist, ite_eq_right h]
  omega

-- On the left of the finger, the finger distance decreases towards the finger.
private theorem fingerDist_lt_of_lt_lt {s : Finset α} {f y y' : α} (hy' : y' ∈ s) (h : y < y')
    (h' : y' < f) : fingerDist s f y' < fingerDist s f y := by
  rw [fingerDist, ite_eq_right (ne_of_gt h'), fingerDist, ite_eq_right (ne_of_gt (h.trans h')),
    min_eq_right (h.trans h').le, max_eq_left (h.trans h').le, min_eq_right h'.le,
    max_eq_left h'.le]
  have : (s.filter fun a => y' < a ∧ a < f) ⊂ s.filter fun a => y < a ∧ a < f := by
    refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.2 ⟨y', ?_, ?_⟩
    · simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, h.trans ha.2.1, ha.2.2⟩
    · simp only [Finset.mem_filter]
      exact ⟨hy', h, h'⟩
    · simp
  have := Finset.card_lt_card this
  omega

-- On the right of the finger, the finger distance increases away from the finger.
private theorem fingerDist_lt_of_lt_lt' {s : Finset α} {f y y' : α} (hy : y ∈ s) (h' : f < y)
    (h : y < y') : fingerDist s f y < fingerDist s f y' := by
  rw [fingerDist, ite_eq_right (ne_of_lt h'), fingerDist, ite_eq_right (ne_of_lt (h'.trans h)),
    min_eq_left h'.le, max_eq_right h'.le, min_eq_left (h'.trans h).le,
    max_eq_right (h'.trans h).le]
  have : (s.filter fun a => f < a ∧ a < y) ⊂ s.filter fun a => f < a ∧ a < y' := by
    refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.2 ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, ha.2.2.trans h⟩
    · simp only [Finset.mem_filter]
      exact ⟨hy, h', h⟩
    · simp
  have := Finset.card_lt_card this
  omega

-- For two keys of `s`, the finger distance plus one is at most the number of keys.
private theorem fingerDist_add_one_le_card {s : Finset α} {f y : α} (hf : f ∈ s) (hy : y ∈ s) :
    fingerDist s f y + 1 ≤ s.card := by
  by_cases hfy : f = y
  · rw [fingerDist, ite_eq_left hfy]
    exact Finset.card_pos.2 ⟨f, hf⟩
  · rw [fingerDist, ite_eq_right hfy]
    have hsub : (s.filter fun a => min f y < a ∧ a < max f y) ⊆ (s.erase f).erase y := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      simp only [Finset.mem_erase]
      refine ⟨fun h => ?_, fun h => ?_, ha.1⟩
      · rw [h] at ha
        simp only [min_lt_iff, lt_max_iff, lt_irrefl, or_false] at ha
        exact lt_asymm ha.2.1 ha.2.2
      · rw [h] at ha
        simp only [min_lt_iff, lt_max_iff, lt_irrefl, false_or] at ha
        exact lt_asymm ha.2.1 ha.2.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hfy, hy⟩),
      Finset.card_erase_of_mem hf] at hcard
    have h2 : 2 ≤ s.card := by
      have := Finset.card_le_card (show ({f, y} : Finset α) ⊆ s by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hf
        · exact hy)
      rwa [Finset.card_pair hfy] at this
    omega

-- The finger weights of the keys of `s` sum to at most `3`.
private theorem sum_fingerWeight_le_three (s : Finset α) (f : α) :
    ∑ y ∈ s, 1 / ((fingerDist s f y : ℝ) + 1) ^ 2 ≤ 3 := by
  classical
  set g : α → ℝ := fun y => 1 / ((fingerDist s f y : ℝ) + 1) ^ 2 with hg
  -- One side of the finger, on which the finger distance is injective and positive.
  have side : ∀ P : Finset α, P ⊆ s → (∀ y ∈ P, y ≠ f) →
      Set.InjOn (fingerDist s f) P → ∑ y ∈ P, g y ≤ 1 := by
    intro P _ hne hinj
    have himg : ∑ k ∈ P.image (fingerDist s f), 1 / ((k : ℝ) + 1) ^ 2 = ∑ y ∈ P, g y :=
      Finset.sum_image hinj
    rw [← himg]
    apply sum_inv_sq_le_one
    intro h0
    obtain ⟨y, hy, hy0⟩ := Finset.mem_image.1 h0
    have := one_le_fingerDist (s := s) (hne y hy).symm
    omega
  have hleft : ∑ y ∈ s.filter (· < f), g y ≤ 1 := by
    refine side _ (Finset.filter_subset _ _) (fun y hy => ne_of_lt (Finset.mem_filter.1 hy).2) ?_
    intro y hy y' hy' hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hd (ne_of_gt (fingerDist_lt_of_lt_lt hy'.1 h hy'.2))
    · exact absurd hd (ne_of_lt (fingerDist_lt_of_lt_lt hy.1 h hy.2))
  have hright : ∑ y ∈ s.filter (f < ·), g y ≤ 1 := by
    refine side _ (Finset.filter_subset _ _)
      (fun y hy => ne_of_gt (Finset.mem_filter.1 hy).2) ?_
    intro y hy y' hy' hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hd (ne_of_lt (fingerDist_lt_of_lt_lt' hy.1 hy.2 h))
    · exact absurd hd (ne_of_gt (fingerDist_lt_of_lt_lt' hy'.1 hy'.2 h))
  have hmid : ∑ y ∈ s.filter (· = f), g y ≤ 1 := by
    calc ∑ y ∈ s.filter (· = f), g y ≤ ∑ y ∈ ({f} : Finset α), g y :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
            simp only [Finset.mem_filter] at hy
            simp [hy.2]) fun _ _ _ => by positivity
      _ = 1 := by simp [hg, fingerDist]
  have hsplit : ∑ y ∈ s, g y =
      ∑ y ∈ s.filter (· < f), g y + ∑ y ∈ s.filter (· = f), g y +
        ∑ y ∈ s.filter (f < ·), g y := by
    rw [← Finset.sum_filter_add_sum_filter_not s (· < f)]
    have h2 : s.filter (fun y => ¬ y < f) = s.filter (· = f) ∪ s.filter (f < ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, not_lt]
      constructor
      · rintro ⟨hy, h⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inr ⟨hy, h⟩
        · exact Or.inl ⟨hy, h.symm⟩
      · rintro (⟨hy, rfl⟩ | ⟨hy, h⟩)
        · exact ⟨hy, le_rfl⟩
        · exact ⟨hy, h.le⟩
    rw [h2, Finset.sum_union]
    · ring
    · rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_filter] at hy hy'
      exact absurd hy'.2 (by rw [hy.2]; exact lt_irrefl f)
  rw [hsplit]
  linarith

/-- **Static finger theorem for splay trees.** Let $t$ be a binary search tree whose keys form a
finite set $s$ of $n$ keys of a linearly ordered type, let $f \in s$ be a key (the finger), and
let $x_0, \dots, x_{m-1}$ be keys of $s$. Splay $t$ successively at $x_0, \dots, x_{m-1}$, and let
the cost of each splay be the number of rotations it performs, or $1$ if it performs none. For a
key $y$, let $d(f, y)$ be the finger distance from $f$ to $y$: $0$ if $y = f$, and otherwise one
plus the number of keys of $s$ strictly between $f$ and $y$. Then the total cost of the $m$
splays is at most

$$
(2 + \log_2 3)\, n \log_2 n + (4 \log_2 3 + 1)\, m + 6 \sum_{j=0}^{m-1} \log_2 (d(f, x_j) + 1).
$$

For $n = 1$ every $x_j$ is $f$, so the bound is $(4 \log_2 3 + 1)\, m$; for $m = 0$ the sums are
empty.

Source: [D. D. Sleator and R. E. Tarjan, *Self-adjusting binary search trees* (§2, Theorem 3,
p. 659)][sleator1985self], stated there as the bound
$O(n \log n + m + \sum_j \log(|i_j - f| + 1))$ for the items $1, \dots, n$; the constants are
derived here. -/
theorem static_finger (xs : ℕ → α) {t : BinaryTree α} (hord : Ordered t) {f : α} (hf : f ∈ t)
    (m : ℕ) (hmem : ∀ j < m, xs j ∈ t) :
    (∑ j ∈ Finset.range m, (cost (xs j) (splayRun xs t j) : ℝ)) ≤
      (2 + Real.logb 2 3) * t.numNodes * Real.logb 2 t.numNodes + (4 * Real.logb 2 3 + 1) * m +
        6 * ∑ j ∈ Finset.range m,
          Real.logb 2 ((fingerDist (inorder t).toFinset f (xs j) : ℝ) + 1) := by
  classical
  set s := (inorder t).toFinset with hs
  set d : α → ℕ := fun y => fingerDist s f y with hd
  set w : α → ℝ := fun y => 1 / ((d y : ℝ) + 1) ^ 2 with hw_def
  have hw : ∀ a, 0 < w a := fun a => by positivity
  have hnd : (inorder t).Nodup := (ordered_inorder hord).imp fun h => ne_of_lt h
  have hfs : f ∈ s := List.mem_toFinset.2 (mem_inorder.2 hf)
  have hn : t.numNodes = s.card := by
    rw [numNodes_eq_length_inorder, hs, List.toFinset_card_of_nodup hnd]
  -- The total weight is at most `3`.
  have hWeq : weight w t = ∑ y ∈ s, w y := by
    rw [weight_eq_sum_inorder, ← List.sum_toFinset _ hnd]
  have hW3 : weight w t ≤ 3 := by
    rw [hWeq]
    exact sum_fingerWeight_le_three s f
  have hWpos : 0 < weight w t := by
    rw [hWeq]
    exact lt_of_lt_of_le (hw f) (Finset.single_le_sum (fun y _ => (hw y).le) hfs)
  have hlogW : Real.logb 2 (weight w t) ≤ Real.logb 2 3 :=
    Real.logb_le_logb_of_le (by norm_num) hWpos hW3
  have hlogw : ∀ y, Real.logb 2 (w y) = -(2 * Real.logb 2 ((d y : ℝ) + 1)) := by
    intro y
    simp only [hw_def]
    rw [one_div, Real.logb_inv, Real.logb_pow]
    push_cast
    ring
  have key := access_sequence_le_weighted hw xs hord m hmem
  -- The accesses.
  have hacc : ∑ j ∈ Finset.range m, (3 * (Real.logb 2 (weight w t) - Real.logb 2 (w (xs j))) + 1) ≤
      (3 * Real.logb 2 3 + 1) * m + 6 * ∑ j ∈ Finset.range m, Real.logb 2 ((d (xs j) : ℝ) + 1) := by
    calc ∑ j ∈ Finset.range m, (3 * (Real.logb 2 (weight w t) - Real.logb 2 (w (xs j))) + 1)
        ≤ ∑ j ∈ Finset.range m, ((3 * Real.logb 2 3 + 1) +
            6 * Real.logb 2 ((d (xs j) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hlogw]
          linarith
      _ = (3 * Real.logb 2 3 + 1) * m +
          6 * ∑ j ∈ Finset.range m, Real.logb 2 ((d (xs j) : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
          ring
  -- The potential term.
  have hpot : ((inorder t).map
      (fun i => Real.logb 2 (weight w t) - Real.logb 2 (w i))).sum ≤
        t.numNodes * (Real.logb 2 3 + 2 * Real.logb 2 t.numNodes) := by
    have hbound : ∀ x ∈ (inorder t).map (fun i => Real.logb 2 (weight w t) - Real.logb 2 (w i)),
        x ≤ Real.logb 2 3 + 2 * Real.logb 2 t.numNodes := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have his : i ∈ s := List.mem_toFinset.2 hi
      have hle : (d i : ℝ) + 1 ≤ t.numNodes := by
        rw [hn]
        exact_mod_cast fingerDist_add_one_le_card hfs his
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
      rw [hlogw]
      linarith
    have := List.sum_le_length_nsmul _ _ hbound
    rw [List.length_map, ← numNodes_eq_length_inorder, nsmul_eq_mul] at this
    exact this
  -- Absorb `n log₂ 3` into `n log₂ n` or into `m log₂ 3`.
  have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hsumd : 0 ≤ ∑ j ∈ Finset.range m, Real.logb 2 ((d (xs j) : ℝ) + 1) :=
    Finset.sum_nonneg fun j _ => Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ d (xs j) := Nat.cast_nonneg _
      linarith)
  have hnlog : 0 ≤ (t.numNodes : ℝ) * Real.logb 2 t.numNodes := by
    rcases Nat.eq_zero_or_pos t.numNodes with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))
  have habsorb : (t.numNodes : ℝ) * Real.logb 2 3 ≤
      Real.logb 2 3 * (t.numNodes * Real.logb 2 t.numNodes) + Real.logb 2 3 * m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact Or.inr hm
    · left
      rcases le_or_gt 2 t.numNodes with h2 | h2
      · have h1 : (1 : ℝ) ≤ Real.logb 2 t.numNodes := by
          rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h2)
        have : (t.numNodes : ℝ) * Real.logb 2 3 ≤
            Real.logb 2 3 * (t.numNodes * Real.logb 2 t.numNodes) := by
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg t.numNodes) hlog3)
          nlinarith
        have : (0 : ℝ) ≤ Real.logb 2 3 * m := mul_nonneg hlog3 (Nat.cast_nonneg m)
        linarith
      · have hn1 : (t.numNodes : ℝ) ≤ m := by
          have : t.numNodes ≤ m := by omega
          exact_mod_cast this
        have := mul_le_mul_of_nonneg_left hn1 hlog3
        have : 0 ≤ Real.logb 2 3 * (t.numNodes * Real.logb 2 t.numNodes) :=
          mul_nonneg hlog3 hnlog
        nlinarith
  rcases habsorb with h | hm
  · nlinarith
  · subst hm
    simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, mul_zero, add_zero]
    nlinarith

end Cslib.Algorithms.Lean.SplayTree
