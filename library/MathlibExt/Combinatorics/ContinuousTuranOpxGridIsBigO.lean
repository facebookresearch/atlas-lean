/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.MeanInequalities
import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

/-!
# Upper bound for continuous Turán numbers of grids

The continuous Turán number of a finite grid with `t` columns is `O(n^(2 - 1/t))`.
The proof counts column subsets in an avoiding matrix, applies the power-mean inequality,
and uses the discrete–continuous comparison. When `X = ∅`, the proof uses `opx_empty`.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1
  (primary text: arXiv:2105.04864), Corollary 3.5 (`integers-2024-A1-cor-3-5`).
  The citation is for nonempty coordinate sets; the empty-product cases are derived here.
-/

namespace MetaMathlibExt

open Finset

private theorem contains_rectangle (X Y : Finset ℝ) (C R : Finset ℕ)
    (hC : C.card = X.card) (hR : R.card = Y.card) (A : Set (ℕ × ℕ))
    (hA : ∀ x ∈ C, ∀ y ∈ R, (x, y) ∈ A) :
    CellsContainPattern A ((X : Set ℝ) ×ˢ (Y : Set ℝ)) := by
  classical
  let eX := (X.orderIsoOfFin rfl).symm.trans (C.orderIsoOfFin hC)
  let eY := (Y.orderIsoOfFin rfl).symm.trans (R.orderIsoOfFin hR)
  let f (x : ℝ) : ℕ := if hx : x ∈ X then eX ⟨x, hx⟩ else 0
  let g (y : ℝ) : ℕ := if hy : y ∈ Y then eY ⟨y, hy⟩ else 0
  refine ⟨f, g, ?_, ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩ x' ⟨q, hq, rfl⟩ hlt
    have hpX : p.1 ∈ X := hp.1
    have hqX : q.1 ∈ X := hq.1
    simpa only [f, dite_eq_left hpX, dite_eq_left hqX, Subtype.coe_lt_coe] using
      eX.strictMono (show (⟨p.1, hpX⟩ : X) < ⟨q.1, hqX⟩ from hlt)
  · rintro y ⟨p, hp, rfl⟩ y' ⟨q, hq, rfl⟩ hlt
    have hpY : p.2 ∈ Y := hp.2
    have hqY : q.2 ∈ Y := hq.2
    simpa only [g, dite_eq_left hpY, dite_eq_left hqY, Subtype.coe_lt_coe] using
      eY.strictMono (show (⟨p.2, hpY⟩ : Y) < ⟨q.2, hqY⟩ from hlt)
  · intro p hp
    have hpX : p.1 ∈ X := hp.1
    have hpY : p.2 ∈ Y := hp.2
    simp only [f, g, dite_eq_left hpX, dite_eq_left hpY]
    exact hA _ (eX ⟨p.1, hp.1⟩).property _ (eY ⟨p.2, hp.2⟩).property

private theorem sum_choose_le (X Y : Finset ℝ) (n : ℕ) (A : Finset (ℕ × ℕ))
    (hfree : ¬ CellsContainPattern (A : Set (ℕ × ℕ)) ((X : Set ℝ) ×ˢ (Y : Set ℝ))) :
    (∑ y ∈ range n, ((range n).filter (fun x => (x, y) ∈ A)).card.choose X.card) ≤
      Y.card * n.choose X.card := by
  classical
  let N (y : ℕ) := (range n).filter fun x => (x, y) ∈ A
  let S := (range n).powersetCard X.card
  let rel (y : ℕ) (C : Finset ℕ) := C ⊆ N y
  have hbelow (C : Finset ℕ) (hC : C ∈ S) :
      ((range n).bipartiteBelow rel C).card ≤ Y.card := by
    by_contra! h
    obtain ⟨R, hR, hcard⟩ := exists_subset_card_eq h.le
    apply hfree
    apply contains_rectangle X Y C R (mem_powersetCard.mp hC).2 hcard
    intro x hx y hy
    have hy' := (mem_bipartiteBelow rel).mp (hR hy)
    exact (mem_filter.mp (hy'.2 hx)).2
  have habove (y : ℕ) : (S.bipartiteAbove rel y).card = (N y).card.choose X.card := by
    have heq : S.bipartiteAbove rel y = (N y).powersetCard X.card := by
      ext C
      simp only [mem_bipartiteAbove, mem_powersetCard, rel, S]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
    rw [heq, card_powersetCard]
  calc
    _ = ∑ y ∈ range n, (S.bipartiteAbove rel y).card := by
      apply sum_congr rfl
      intro y hy
      exact (habove y).symm
    _ = ∑ C ∈ S, ((range n).bipartiteBelow rel C).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ C ∈ S, Y.card := sum_le_sum hbelow
    _ = Y.card * n.choose X.card := by simp [S, mul_comm]

private theorem sum_degree_le (n t s : ℕ) (ht : 1 ≤ t) (hn : 0 < n) (d : ℕ → ℕ)
    (hchoose : (∑ y ∈ range n, (d y).choose t) ≤ s * n.choose t) :
    (∑ y ∈ range n, (d y : ℝ)) ≤
      ((t : ℝ) + ((t.factorial * s : ℕ) : ℝ) ^ (1 / (t : ℝ))) *
        (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
  let u (y : ℕ) : ℝ := (d y + 1 - t : ℕ)
  let K : ℝ := (t.factorial * s : ℕ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfact : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have hu (y : ℕ) : 0 ≤ u y := Nat.cast_nonneg _
  have hU : (∑ y ∈ range n, u y ^ t) ≤ K * (n : ℝ) ^ t := by
    calc
      _ ≤ ∑ y ∈ range n, ((d y).choose t : ℝ) * t.factorial := by
        apply sum_le_sum
        intro y hy
        exact (div_le_iff₀ hfact).mp (Nat.pow_le_choose (α := ℝ) t (d y))
      _ = (∑ y ∈ range n, ((d y).choose t : ℝ)) * t.factorial := by rw [sum_mul]
      _ ≤ ((s * n.choose t : ℕ) : ℝ) * t.factorial := by
        apply mul_le_mul_of_nonneg_right _ hfact.le
        exact_mod_cast hchoose
      _ ≤ K * (n : ℝ) ^ t := by
        have hc : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
        dsimp [K]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s)]
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hmean := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := u) (range n) ht1
    (fun y _ => hu y)
  simp only [card_range, Real.rpow_natCast] at hmean
  have htotal : (∑ y ∈ range n, u y) ^ t ≤
      (n : ℝ) ^ ((t : ℝ) - 1) * (K * (n : ℝ) ^ t) :=
    hmean.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hroot : (∑ y ∈ range n, u y) ≤
      K ^ (1 / (t : ℝ)) * (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
    have hnonneg : 0 ≤ ∑ y ∈ range n, u y := sum_nonneg (fun y _ => hu y)
    apply (Real.rpow_le_rpow_iff hnonneg (by positivity) ht0).mp
    rw [Real.rpow_natCast]
    refine htotal.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hK, one_div_mul_cancel ht0.ne', Real.rpow_one,
      ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
    have he : (2 - 1 / (t : ℝ)) * t = (t : ℝ) - 1 + t := by field_simp; ring
    rw [he, Real.rpow_add hn0]
    ring
  have hlinear : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
    have hne : 1 ≤ 2 - 1 / (t : ℝ) := by
      have : 1 / (t : ℝ) ≤ 1 := by
        simpa only [one_div_one] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ht1
      linarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hne
  calc
    _ ≤ ∑ y ∈ range n, ((t : ℝ) + u y) := by
      apply sum_le_sum
      intro y hy
      have h : d y ≤ t + (d y + 1 - t) := by omega
      dsimp [u]
      exact_mod_cast h
    _ = (n : ℝ) * t + ∑ y ∈ range n, u y := by simp [sum_add_distrib]
    _ ≤ (t : ℝ) * (n : ℝ) ^ (2 - 1 / (t : ℝ)) +
        K ^ (1 / (t : ℝ)) * (n : ℝ) ^ (2 - 1 / (t : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hlinear (Nat.cast_nonneg t)]
    _ = _ := by dsimp [K]; ring

private theorem patternEx_grid_bound (X Y : Finset ℝ) (n : ℕ) (hX : 1 ≤ X.card)
    (hn : 0 < n) :
    (patternEx n ((X : Set ℝ) ×ˢ (Y : Set ℝ)) : ℝ) ≤
      ((X.card : ℝ) + ((X.card.factorial * Y.card : ℕ) : ℝ) ^ (1 / (X.card : ℝ))) *
        (n : ℝ) ^ (2 - 1 / (X.card : ℝ)) := by
  classical
  have hb : 0 ≤ ((X.card : ℝ) + ((X.card.factorial * Y.card : ℕ) : ℝ) ^
      (1 / (X.card : ℝ))) * (n : ℝ) ^ (2 - 1 / (X.card : ℝ)) := by positivity
  rw [← Nat.le_floor_iff hb]
  apply csSup_le'
  rintro k ⟨A, hA, rfl, hfree⟩
  rw [Nat.le_floor_iff hb]
  let N (y : ℕ) := (range n).filter fun x => (x, y) ∈ A
  have hcard : A.card = ∑ y ∈ range n, (N y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range n)
      (fun p hp => (mem_product.mp (hA hp)).2)]
    apply sum_congr rfl
    intro y hy
    apply card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨hpA, hpy⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (hA hpA)).1,
        by simpa only [← hpy, Prod.mk.eta] using hpA⟩
    · intro p hp q hq heq
      exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · intro x hx
      exact ⟨(x, y), mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
  rw [hcard, Nat.cast_sum]
  exact sum_degree_le n X.card Y.card hX hn (fun y => (N y).card)
    (sum_choose_le X Y n A hfree)

/-- **Upper bound for the continuous Turán number of a grid.** Let $X$ and $Y$ be finite sets of
real numbers, and put $P = X \times Y$ and $t = |X|$. Then
$\operatorname{opx}(n, P) = O(n^{2 - 1/t})$ as the natural number $n$ tends to infinity, where for
$t = 0$ (so that $P$ is empty) the exponent $2 - 1/t$ is read as $2$.

Source for nonempty $X$ and $Y$ (the empty-product cases are derived here): Jesse Geneson,
*Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.5
(`integers-2024-A1-cor-3-5`). -/
public theorem opx_grid_isBigO (X Y : Finset ℝ) :
    (fun n : ℕ => opx n ((X : Set ℝ) ×ˢ (Y : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (X.card : ℝ))) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [Finset.coe_empty, Set.empty_prod, opx_empty]
    exact Asymptotics.isBigO_zero _ _
  · refine (opx_isBigO_patternEx (X.finite_toSet.prod Y.finite_toSet)).trans ?_
    refine Asymptotics.IsBigO.of_bound
      ((X.card : ℝ) + ((X.card.factorial * Y.card : ℕ) : ℝ) ^ (1 / (X.card : ℝ))) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact patternEx_grid_bound X Y n hX.card_pos (by omega)

end MetaMathlibExt
