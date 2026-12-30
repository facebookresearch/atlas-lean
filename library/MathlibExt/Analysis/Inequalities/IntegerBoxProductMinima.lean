/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
import MathlibExt.Analysis.Inequalities.BoxProductMinima

/-!
# Minimum products of integers with a prescribed sum

Each coordinate has its own positive lower and upper bounds. For common bounds we relate
the minimum to the sharp real inequality `Real.box_product_lower`.
-/

@[expose] public section

open Finset

namespace Int

variable {n : ℕ}

private lemma box_sum_nonempty {a b : Fin n → ℤ} (h : b ≤ a) {N : ℤ}
    (hlo : ∑ i, b i ≤ N) (hhi : N ≤ ∑ i, a i) :
    ((Icc b a).filter fun y ↦ ∑ i, y i = N).Nonempty := by
  induction N, hlo using Int.leInduction with
  | base => exact ⟨b, by simp [h]⟩
  | succ N _ ih =>
    have hlt := Int.lt_iff_add_one_le.mpr hhi
    obtain ⟨y, hy⟩ := ih hlt.le
    simp only [mem_filter, mem_Icc] at hy
    obtain ⟨⟨lo, hi⟩, hs⟩ := hy
    obtain ⟨j, hj, hjlt⟩ := exists_lt_of_sum_lt (hs.trans_lt hlt)
    refine ⟨Function.update y j (y j + 1), mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact le_update_iff.mpr ⟨Int.le_add_one (lo j), fun i _ ↦ lo i⟩
    · exact update_le_iff.mpr ⟨Int.lt_iff_add_one_le.mp hjlt, fun i _ ↦ hi i⟩
    · rw [sum_update_of_mem hj, sdiff_singleton_eq_erase, add_right_comm, add_sum_erase _ y hj, hs]

/-- **The product minimum with lower and upper bounds.** Let $n \ge 1$ and let
$1 \le b_i \le a_i$ be integer bounds. For an integer $N$ with
$\sum_i b_i \le N \le \sum_i a_i$, take the least product $\prod_i y_i$ over integer
tuples satisfying $b_i \le y_i \le a_i$ and $\sum_i y_i = N$.
For $N < \sum_i b_i$, take $\prod_i b_i$.
The hypotheses `_hn` and `_hb` specify the dimension and positivity conditions. Existence
of the minimum only needs the ordering of the bounds and the constraints on the sum.

Source: Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt,
[*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566),
*Combinatorics, Probability and Computing* 27 (2018), 310–333.
[arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §2.1, p. 5, definition preceding
Lemma 2.2 (not read; unverified). -/
def boxProductMinimum (_hn : 1 ≤ n) (a b : Fin n → ℤ) (_hb : ∀ i, 1 ≤ b i) (h : b ≤ a)
    (N : ℤ) (hN : N ≤ ∑ i, a i) : ℤ :=
  if hlo : ∑ i, b i ≤ N then
    let ys := (Icc b a).filter fun y ↦ ∑ i, y i = N
    (ys.image fun y ↦ ∏ i, y i).min' (by
      exact (box_sum_nonempty h hlo hN).image fun y ↦ ∏ i, y i)
  else ∏ i, b i

/-- For $n \ge 1$, integer bounds $1 \le b_i \le a_i$ and an integer $N \le \sum_i a_i$, the product
minimum equals $\prod_i b_i$ when $N < \sum_i b_i$. When $\sum_i b_i \le N$, it is the least
product attained by an integer tuple in the box with sum $N$. -/
theorem boxProductMinimum_spec (hn : 1 ≤ n) (a b : Fin n → ℤ) (hb : ∀ i, 1 ≤ b i)
    (h : b ≤ a) (N : ℤ) (hN : N ≤ ∑ i, a i) :
    (N < ∑ i, b i → boxProductMinimum hn a b hb h N hN = ∏ i, b i) ∧
    (∑ i, b i ≤ N → IsLeast ((fun y : Fin n → ℤ ↦ ∏ i, y i) ''
      {y | y ∈ Set.Icc b a ∧ ∑ i, y i = N}) (boxProductMinimum hn a b hb h N hN)) := by
  constructor
  · intro hlo
    rw [boxProductMinimum, dite_eq_right hlo.not_ge]
  intro hlo
  rw [boxProductMinimum, dite_eq_left hlo]
  simpa only [coe_image, coe_filter, mem_Icc, Set.mem_Icc] using
    isLeast_min' _ ((box_sum_nonempty h hlo hN).image fun y ↦ ∏ i, y i)

/-- For natural numbers $p,q$ and integers $1 \le l \le c \le u$, the minimum product of
$p + q + 1$ integers in $[l,u]$ with sum $pl + qu + c$ equals $l^p u^q c$, the sharp
lower bound for real tuples with the same constraints. -/
theorem boxProductMinimum_const (p q : ℕ) {l u c : ℤ} (hl : 1 ≤ l) (hc : c ∈ Set.Icc l u) :
    boxProductMinimum (n := p + q + 1) (Nat.succ_pos _) (fun _ ↦ u) (fun _ ↦ l)
      (fun _ ↦ hl) (fun _ ↦ hc.1.trans hc.2) (p * l + q * u + c) (by
        have hlu := hc.1.trans hc.2
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        gcongr
        exact hc.2) = l ^ p * u ^ q * c := by
  have hlu := hc.1.trans hc.2
  let y : Fin (p + q + 1) → ℤ :=
    Fin.snoc (Fin.append (fun _ : Fin p ↦ l) (fun _ : Fin q ↦ u)) c
  have hy (i) : y i ∈ Set.Icc l u := by
    refine Fin.lastCases (by simpa [y] using hc) (fun j ↦ ?_) i
    simp only [y, Fin.snoc_castSucc]
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp [Fin.append_left, hlu]
    · simp [Fin.append_right, hlu]
  have hs : ∑ i, y i = p * l + q * u + c := by
    dsimp only [y]
    rw [Fin.sum_snoc, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hlo := sum_le_sum (s := univ) fun i _ ↦ (hy i).1
  rw [hs] at hlo
  refine ((boxProductMinimum_spec _ _ _ _ _ _ _).2 hlo).unique ⟨?_, ?_⟩
  · refine ⟨y, ⟨⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩, hs⟩, ?_⟩
    dsimp only [y]
    rw [Fin.prod_snoc, Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · rintro _ ⟨x, ⟨⟨hxlo, hxhi⟩, hxsum⟩, rfl⟩
    have h := Real.box_product_lower (a := l) (b := u) (c := c)
      (p := p) (q := q) (x := fun i ↦ (x i : ℝ))
      (by exact_mod_cast (zero_lt_one.trans_le hl))
      ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
      (fun i ↦ ⟨by exact_mod_cast hxlo i, by exact_mod_cast hxhi i⟩)
      (by exact_mod_cast hxsum)
    exact_mod_cast h

end Int
