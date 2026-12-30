/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A summation bound for the ghost-weighted imbalance of a stopped exploration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

private noncomputable def weight (s x : ℝ) : ℝ := 4 * s ^ 2 / (1 + s * x) ^ 2

private theorem weight_anti {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    weight s y ≤ weight s x := by
  have hden : 0 < 1 + s * x := by positivity
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden)
    (pow_le_pow_left₀ hden.le (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hxy hs)) 2)

private theorem weight_increment {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * weight s y ≤ 4 * s * ((1 + s * x)⁻¹ - (1 + s * y)⁻¹) := by
  have hy := hx.trans hxy
  have h1 : 0 < 1 + s * x := by positivity
  have h2 : 0 < 1 + s * y := by positivity
  unfold weight
  field_simp
  nlinarith [mul_nonneg (pow_nonneg hs 3) (sq_nonneg (y-x)), mul_nonneg hs (sub_nonneg.mpr hxy)]

private theorem ghost_weight {h : ℝ} (hh : 0 < h) {n : ℝ} (hn : 0 < n) :
    (1 - Real.exp (-h*n)) / n ≤ weight (Real.sqrt h) (Real.sqrt n) := by
  let s := Real.sqrt h
  let r := Real.sqrt n
  have hs : 0 < s := Real.sqrt_pos.mpr hh
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hss : s ^ 2 = h := Real.sq_sqrt hh.le
  have hrr : r ^ 2 = n := Real.sq_sqrt hn.le
  have he : 1 - Real.exp (-h*n) ≤ h*n := by linarith [Real.add_one_le_exp (-h*n)]
  have he' : 1 - Real.exp (-h*n) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hden : 0 < 1 + s*r := by positivity
  change _ ≤ 4 * s ^ 2 / (1 + s*r) ^ 2
  by_cases ha : s*r ≤ 1
  · apply le_trans ((div_le_iff₀ hn).mpr he)
    rw [le_div_iff₀ (sq_pos_of_pos hden)]
    have hd := pow_le_pow_left₀ hden.le (show 1 + s*r ≤ 2 by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left hd hh.le]
  · apply (div_le_div_of_nonneg_right he' hn.le).trans
    rw [div_le_div_iff₀ hn (sq_pos_of_pos hden)]
    have hd := pow_le_pow_left₀ hden.le (show 1 + s*r ≤ 2*(s*r) by linarith) 2
    rw [← hrr]; nlinarith [hd]

/-- **Ghost-weighted stopping sum.** Suppose $b_j\ge0$ and $\sum_{j<m}b_j\le c\sqrt m$
for all $m$. Then $\sum_{j\ge0}b_j(1-e^{-h(j+1)})/(j+1)\le4c\sqrt h$ for $h>0$. For a
stopped exploration one takes $b_j=\mathbb E[|Z_{j+1}|;T=j+1]$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ghost_stopping_sum_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {c h : ℝ} (hc : 0 ≤ c)
    (hh : 0 < h) (hB : ∀ m : ℕ, ∑ j ∈ Finset.range m, b j ≤ c * Real.sqrt m) :
    ∑' j : ℕ, b j * ((1 - Real.exp (-h * (j + 1 : ℕ))) / (j + 1 : ℕ)) ≤ 4*c*Real.sqrt h := by
  let s := Real.sqrt h
  let r (j : ℕ) := Real.sqrt (j : ℝ)
  let B (j : ℕ) := ∑ i ∈ Finset.range j, b i
  let W j := weight s (r j)
  let Z j := 4*c*s*(1 - (1 + s*r j)⁻¹)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr (j : ℕ) : 0 ≤ r j := Real.sqrt_nonneg _
  have hm (j : ℕ) : r j ≤ r (j+1) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
  have hW (j : ℕ) : 0 ≤ W j := div_nonneg (by positivity) (sq_nonneg _)
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, b j * W (j+1)) + (c*r n-B n)*W n ≤ Z n := by
    induction n with
    | zero => simp [B, r, Z]
    | succ n ih =>
      have hleft : 0 ≤ c*r n - B n := sub_nonneg.mpr (hB n)
      have hdrop := mul_le_mul_of_nonneg_left (weight_anti hs (hr n) (hm n)) hleft
      have hinc := mul_le_mul_of_nonneg_left (weight_increment hs (hr n) (hm n)) hc
      change (c*r n - B n)*W (n+1) ≤ _ at hdrop
      change c * ((r (n+1) - r n)*W (n+1)) ≤ _ at hinc
      have hBn : B (n+1) = B n + b n := Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ, hBn]
      dsimp only [Z] at ih ⊢
      linarith only [ih, hdrop, hinc]
  let f (j : ℕ) := b j * ((1 - Real.exp (-h * (j + 1 : ℕ))) / (j + 1 : ℕ))
  have hpos (j : ℕ) : (0 : ℝ) < (j+1 : ℕ) := by positivity
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (hb j) (div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hh.le) (hpos j).le))) (hpos j).le)
  have hF (n : ℕ) : ∑ j ∈ Finset.range n, f j ≤ 4*c*s := by
    calc _ ≤ ∑ j ∈ Finset.range n, b j * W (j+1) := Finset.sum_le_sum fun j _ =>
               mul_le_mul_of_nonneg_left (ghost_weight hh (hpos j)) (hb j)
         _ ≤ Z n := (le_add_of_nonneg_right
             (mul_nonneg (sub_nonneg.mpr (hB n)) (hW n))).trans (hsum n)
         _ ≤ _ := mul_le_of_le_one_right (by positivity)
             (sub_le_self _ (inv_nonneg.mpr (by positivity)))
  exact Real.tsum_le_of_sum_range_le hf hF

end MathlibExt.Probability.PercolationLocality
