/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Unique interval inventory at the pooled survival optimum

Vadhan models sampling by finite seed sets; the pooled survival optimum and its
identification of an interval inventory are derived here.

## References

* [S. P. Vadhan, *Pseudorandomness* (§3.5.4, Definition 3.29, p. 71)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace MathlibExt.Probability.IntervalTicketSurvivalEnvelope
open Finset

/-- **Tickets present throughout an inspection window.**
For a natural number $n$, an integer function $w$ on pairs of natural numbers, and natural
numbers $l$ and $r$, this is $\sum_{i < l} \sum_{j = r}^{n} w(i, j)$. Reading $w(i, j)$ as
the number of tickets active on dates $i + 1$ through $j$, for $l \le r$ it counts the
tickets with $i < j \le n$ whose activity interval contains dates $l$ through $r$, and for
$l = r$ those present on date $l$.

Vadhan defines samplers from finite random seeds; the contiguous-activity inspection sum is
defined here.

Source: [S. P. Vadhan, *Pseudorandomness* (§3.5.4, Definition 3.29,
p. 71)][vadhan2012pseudorandomness]. -/
def survive (n : ℕ) (w : ℕ → ℕ → ℤ) (l r : ℕ) :=
  ∑ i ∈ range l, ∑ j ∈ Ico r (n + 1), w i j

private noncomputable def low (d : ℕ → ℤ) (x y : ℕ) :=
  if h : x ≤ y then (Icc x y).inf' (nonempty_Icc.mpr h) d else 0

private theorem left (d : ℕ → ℤ) {x y : ℕ} (h : x + 1 ≤ y) :
    low d x y = min (d x) (low d (x + 1) y) := by
  simp only [low, dite_eq_left h, dite_eq_left (show x ≤ y by omega)]
  have eq := insert_Icc_add_one_left_eq_Icc (show x ≤ y by omega)
  simpa only [eq] using inf'_insert (b := x) (nonempty_Icc.mpr h) d

private theorem right (d : ℕ → ℤ) {x y : ℕ} (h : x ≤ y) :
    low d x (y + 1) = min (d (y + 1)) (low d x y) := by
  simp only [low, dite_eq_left h, dite_eq_left (show x ≤ y + 1 by omega)]
  have eq := insert_Icc_right_eq_Icc_add_one (show x ≤ y + 1 by omega)
  simpa only [eq] using inf'_insert (b := y + 1) (nonempty_Icc.mpr h) d

private theorem recover (n : ℕ) (w : ℕ → ℕ → ℤ) (i j : ℕ) (le : j ≤ n) :
    w i j = survive n w (i + 1) j - survive n w i j -
      (survive n w (i + 1) (j + 1) - survive n w i (j + 1)) := by
  simp only [survive, sum_range_succ, add_sub_cancel_left]
  rw [sum_Ico_eq_sub _ (by omega : j ≤ n + 1), sum_Ico_eq_sub _ (by omega : j + 1 ≤ n + 1),
      sum_range_succ (n := j)]
  omega

/-- **A pooled survival score has one optimal interval inventory at fixed occupancies.**
Let $n$ be a natural number and $d$ an integer function on the natural numbers with
$d(i)\ge0$ for every $i$, $d(0)=0$ and $d(n+1)=0$. An inventory is an integer function $w$ on
pairs of natural numbers, $w(i,j)$ counting the tickets active on dates $i+1$ through $j$; write
$S_w(l,r)=\sum_{i<l}\sum_{j=r}^{n}w(i,j)$. Let $c$ be an integer function on pairs with
$c(l,r)>0$ whenever $0\le l\le r\le n$, and put
$\operatorname{score}(w)=\sum_{0\le l\le r\le n}c(l,r)\,S_w(l,r)$. Then, for this $c$, there is an
inventory $w$ with $w(i,j)\ge0$ whenever $i<j\le n$ and $S_w(l,r)=\min_{l\le k\le r}d(k)$
whenever $l\le r\le n$, such that every inventory $v$ with $v(i,j)\ge0$ whenever $i<j\le n$
and $S_v(i,i)=d(i)$ for every $i\le n$ satisfies
$\operatorname{score}(v)\le\operatorname{score}(w)$, with equality
if and only if $v(i,j)=w(i,j)$ whenever $i<j\le n$.

Vadhan models finite-seed samplers; uniqueness from a pooled run-survival optimum and the
joint realization of its window bounds are derived here.

Source: [S. P. Vadhan, *Pseudorandomness* (§3.5.4, Definition 3.29,
p. 71)][vadhan2012pseudorandomness]. -/
theorem envelope (n : ℕ) (d : ℕ → ℤ) (nz : ∀ i, 0 ≤ d i) (start : d 0 = 0) (stop : d (n + 1) = 0)
    (c : ℕ → ℕ → ℤ) (posCost : ∀ l r, l ≤ r → r ≤ n → 0 < c l r) :
    let score := fun (w : ℕ → ℕ → ℤ) ↦
      ∑ l ∈ range (n + 1), ∑ r ∈ Ico l (n + 1), c l r * survive n w l r
    ∃ w : ℕ → ℕ → ℤ, (∀ i j, i < j → j ≤ n → 0 ≤ w i j) ∧
      (∀ l r, ∀ le : l ≤ r, r ≤ n → survive n w l r = (Icc l r).inf' (nonempty_Icc.mpr le) d) ∧
      ∀ v : ℕ → ℕ → ℤ, (∀ i j, i < j → j ≤ n → 0 ≤ v i j) →
        (∀ i, i ≤ n → survive n v i i = d i) → score v ≤ score w ∧
          (score v = score w ↔ ∀ i j, i < j → j ≤ n → v i j = w i j) := by
  classical
  intro score; let H := low d
  have bound {i j k : ℕ} (h : k ∈ Icc i j) : H i j ≤ d k := by
    rw [show H i j = low d i j from rfl, low,
        dite_eq_left ((mem_Icc.mp h).1.trans (mem_Icc.mp h).2)]
    exact inf'_le d h
  have non {i j : ℕ} (le : i ≤ j) : 0 ≤ H i j := by
    simp only [H, low, dite_eq_left le]; exact le_inf' _ _ (fun k _ ↦ nz k)
  have first (j) : H 0 j = 0 := le_antisymm ((bound (mem_Icc.mpr ⟨le_rfl, Nat.zero_le
      j⟩)).trans_eq start) (non (Nat.zero_le j))
  have last (i) (h : i ≤ n + 1) : H i (n + 1) = 0 := le_antisymm ((bound (mem_Icc.mpr
      ⟨h, le_rfl⟩)).trans_eq stop) (non h)
  let f := fun i j ↦ H (i + 1) j - H i j
  let w := fun i j ↦ f i j - f i (j + 1)
  have row (i r) (hi : i < n) (hr : r ≤ n + 1) : (∑ j ∈ Ico r (n + 1), w i j) = f i r := by
    have e := sum_Ico_sub (f i) hr; dsimp only [w]; rw [sum_sub_distrib] at e ⊢
    simp only [f, last _ (show i + 1 ≤ n + 1 by omega), last _ (show i ≤ n + 1 by omega),
        sub_self] at e
    dsimp [f]
    omega
  have joint (l r) (hl : l ≤ n) (hr : r ≤ n) : survive n w l r = H l r := by
    dsimp only [survive]; calc
      _ = ∑ i ∈ range l, f i r := sum_congr rfl (fun i hi ↦ row i r ((mem_range.mp hi).trans_le
          hl) (by omega))
      _ = _ := by dsimp only [f]; rw [sum_range_sub (fun i ↦ H i r), first, sub_zero]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j ij _
    dsimp only [w, f, H]
    rw [left d (show i + 1 ≤ j by omega), right d (show i + 1 ≤ j by omega),
        left d (show i + 1 ≤ j + 1 by omega), right d (show i + 1 ≤ j by omega)]
    omega
  · intro l r le hi; rw [joint l r (le.trans hi) hi]; simp only [H, low, dite_eq_left le]
  · intro v pos census
    have shrink {l r k : ℕ} (lk : l ≤ k) (kr : k ≤ r) (rn : r ≤ n) : survive n v l r ≤ d k := by
      rw [← census k (kr.trans rn)]; dsimp only [survive]
      apply (sum_le_sum (s := range l) (g := fun i ↦ ∑ j ∈ Ico k (n + 1), v i j) _).trans
      · apply sum_le_sum_of_subset_of_nonneg (range_mono lk); intro i hi _
        apply sum_nonneg
        intro j hj
        have z := (mem_Ico.mp hj).2
        exact pos i j ((mem_range.mp hi).trans_le (mem_Ico.mp hj).1) (by omega)
      · intro i hi
        apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico kr le_rfl); intro j hj _
        have z := (mem_Ico.mp hj).2
        exact pos i j ((mem_range.mp hi).trans_le (lk.trans (mem_Ico.mp hj).1)) (by omega)
    have upper (l r : ℕ) (le : l ≤ r) (rn : r ≤ n) : survive n v l r ≤ survive n w l r := by
      rw [joint l r (le.trans rn) rn]; simp only [H, low, dite_eq_left le]
      apply le_inf'; intro k hk; exact shrink (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 rn
    let diff := fun l r ↦ c l r * (survive n w l r - survive n v l r)
    have nn (l r) (hr : r ∈ Ico l (n + 1)) : 0 ≤ diff l r := by
      have z := mem_Ico.mp hr; have rn : r ≤ n := by omega
      exact mul_nonneg (posCost l r z.1 rn).le (sub_nonneg.mpr (upper l r z.1 rn))
    have gap : score w - score v = ∑ l ∈ range (n + 1), ∑ r ∈ Ico l (n + 1), diff l r := by
      dsimp [score, diff]; simp only [mul_sub, sum_sub_distrib]
    refine ⟨sub_nonneg.mp (gap ▸ sum_nonneg (fun l _ ↦ sum_nonneg (fun r hr ↦ nn l r hr))), ?_⟩
    constructor
    · intro tie; rw [tie, sub_self] at gap
      have eq (l r : ℕ) (le : l ≤ r) (rn : r ≤ n + 1) : survive n w l r = survive n v l r := by
        by_cases lastR : r = n + 1
        · subst r; simp [survive]
        have h := (sum_eq_zero_iff_of_nonneg (fun l _ ↦ sum_nonneg (fun r hr ↦ nn l r hr))).1
            gap.symm l (mem_range.mpr (by omega))
        have e := (sum_eq_zero_iff_of_nonneg (fun r hr ↦ nn l r hr)).1 h r (mem_Ico.mpr ⟨le, by
            omega⟩)
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (posCost l r le (by omega)).ne')
      intro i j ij jn; rw [recover n v i j jn, recover n w i j jn]
      rw [eq _ _ ij (by omega), eq _ _ ij.le (by omega), eq _ _ (by omega : i + 1 ≤ j + 1) (by
          omega), eq _ _ (by omega : i ≤ j + 1) (by omega)]
    · intro equal
      dsimp only [score]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro r hr
      congr 1
      dsimp only [survive]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have h := (mem_Ico.mp hj).2
      exact equal i j ((mem_range.mp hi).trans_le ((mem_Ico.mp hr).1.trans (mem_Ico.mp hj).1))
        (by omega)

end MathlibExt.Probability.IntervalTicketSurvivalEnvelope
