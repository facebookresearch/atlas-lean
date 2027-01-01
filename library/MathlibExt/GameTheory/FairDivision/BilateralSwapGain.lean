/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Bilateral exchanges of divisible holdings -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BilateralSwapGain

open Finset

/-- **Common gain from a two-item exchange.** The first agent transfers quantity $s$ of
its item to the second and receives quantity $t$ of the other's item. The first agent's
per-unit values for these items are $a,b$; the second agent's are $c,d$. Both valuations
are additive. The common gain is the smaller utility change, so it is positive exactly
when both prefer the exchange to their original holdings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, p. 211, states Pareto optimality as a
bargaining requirement. This exchange statistic is defined here. -/
def gain (a b c d s t : ℝ) := min (b * t - a * s) (c * s - d * t)

/-- **Exact maximum gain shared by both traders.** Suppose all four unit values are positive
and the available quantities are $S,T≥0$. Put $z=\min(S/(b+d),T/(a+c))$. The greatest
common gain attainable without side payments is $\max(0,(bc-ad)z)$. If $bc≥ad$, the amounts
$(b+d)z$ and $(a+c)z$ attain it and equalize the gains. If $bc≤ad$, declining the trade
attains the optimum. With positive inventories, mutual strict improvement is possible
precisely when $bc>ad$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, p. 211, gives the Pareto criterion.
The bounded two-item optimum and attaining quantities are proved here. -/
theorem common (a b c d S T : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : 0 ≤ S) (ht : 0 ≤ T) : let D := b * c - a * d; let z := min (S / (b + d)) (T / (a + c))
    IsGreatest {g : ℝ | ∃ s ∈ Set.Icc 0 S, ∃ t ∈ Set.Icc 0 T, gain a b c d s t=g}
      (max 0 (D * z)) := by
  intro D z; have ac := add_pos ha hc; have bd := add_pos hb hd
  have Z : 0 ≤ z := le_min (div_nonneg hs bd.le) (div_nonneg ht ac.le)
  constructor
  · by_cases sign : 0 ≤ D * z
    · rw [max_eq_right sign]
      refine ⟨(b + d) * z,⟨mul_nonneg bd.le Z, ?_⟩, (a + c) * z,⟨mul_nonneg ac.le Z, ?_⟩, ?_⟩
      · rw [mul_comm]; exact (le_div_iff₀ bd).mp (min_le_left ..)
      · rw [mul_comm]; exact (le_div_iff₀ ac).mp (min_le_right ..)
      · dsimp [gain, D]; ring_nf; simp
    · rw [max_eq_left (le_of_not_ge sign)]; exact ⟨0,⟨le_rfl, hs⟩, 0,⟨le_rfl, ht⟩, by simp [gain]⟩
  · rintro _ ⟨s, sbox, t, tbox, rfl⟩; let g := gain a b c d s t
    have x : g ≤ b * t - a * s := min_le_left ..; have y : g ≤ c * s - d * t := min_le_right ..
    have B : g * (b + d) ≤ D * s := by
      dsimp [D]; linarith [mul_le_mul_of_nonneg_left x hd.le, mul_le_mul_of_nonneg_left y hb.le]
    have A : g * (a + c) ≤ D * t := by
      dsimp [D]; linarith [mul_le_mul_of_nonneg_left x hc.le, mul_le_mul_of_nonneg_left y ha.le]
    change g ≤ _; by_cases pos : 0 ≤ D
    · apply le_trans _ (le_max_right ..); dsimp only [z]
      rw [mul_min_of_nonneg _ _ pos]; apply le_min
      · rw [← mul_div_assoc, le_div_iff₀ bd]; exact B.trans (mul_le_mul_of_nonneg_left sbox.2 pos)
      · rw [← mul_div_assoc, le_div_iff₀ ac]; exact A.trans (mul_le_mul_of_nonneg_left tbox.2 pos)
    · apply le_trans _ (le_max_left ..); apply nonpos_of_mul_nonpos_left (b := b + d) _ bd
      exact B.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) sbox.1)

/-- **Pairwise detection of all mutually beneficial redistributions.** Two agents start
with disjoint nonempty finite sets of items, one divisible unit of each. Both assign positive
values to every item. Some redistribution strictly improves both total utilities exactly
when some single pair, one item initially on each side, has $b_jc_i>a_id_j$. Thus testing
only the two-item trades loses no strict improvements. The claim does not require prices,
cash transfers, or identical item rankings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, p. 211, includes Pareto optimality.
The pairwise characterization for additive divisible items is proved here. -/
theorem pairwise {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (a c : I → ℝ) (b d : J → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (hb : ∀ j, 0 < b j) (hd : ∀ j, 0 < d j) :
    (∃ s : I → ℝ, ∃ t : J → ℝ, (∀ i, s i ∈ Set.Icc 0 1) ∧ (∀ j, t j ∈ Set.Icc 0 1) ∧
      (∑ i, a i * s i) < (∑ j, b j * t j) ∧ (∑ j, d j * t j) < ∑ i, c i * s i) ↔
      ∃ i j, a i * d j < b j * c i := by
  classical
  constructor
  · rintro ⟨s, t, ns, nt, left, right⟩; by_contra! all
    obtain ⟨k, _, top⟩ := exists_max_image univ (fun j => b j / d j) univ_nonempty
    let p := b k / d k; have pos : 0 < p := div_pos (hb _) (hd _)
    have ub (j) : b j ≤ p * d j := (div_le_iff₀ (hd j)).1 (top j (mem_univ _))
    have lb (i) : p * c i ≤ a i := by
      dsimp [p]; rw [div_mul_eq_mul_div, div_le_iff₀ (hd k)]; exact all i k
    have H := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right (ub j) (nt j).1
    have K := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (lb i) (ns i).1
    simp_rw [mul_assoc,← mul_sum] at H K; linarith [mul_lt_mul_of_pos_left right pos]
  · rintro ⟨i, j, prof⟩
    have top := (common (a i) (b j) (c i) (d j) 1 1 (ha _) (hb _) (hc _) (hd _)
      zero_le_one zero_le_one).1
    obtain ⟨s, box, t, box', hit⟩ := top
    have z : 0 < min (1 / (b j + d j)) (1 / (a i + c i)) := lt_min (by positivity [hb j, hd j])
      (by positivity [ha i, hc i])
    have win := (mul_pos (sub_pos.mpr prof) z).trans_le (le_max_right 0 _)
    rw [← hit] at win; obtain ⟨l, r⟩ := lt_min_iff.mp win
    refine ⟨fun h => if h=i then s else 0, fun k => if k=j then t else 0, ?_, ?_, ?_, ?_⟩
    · intro h; dsimp only; split_ifs <;> simp [box]
    · intro k; dsimp only; split_ifs <;> simp [box']
    all_goals simp [mul_ite]; linarith

end MathlibExt.GameTheory.BilateralSwapGain
