/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.RandomVotes
import Mathlib.Tactic

/-!
# Capping the votes at each step

For a `BoxShape`, divide each row of nonnegative votes by the larger of one and
its total on `[1,y]`. For target weights in `[0,1]` this increases the
exponential bound for missed points by at most the removed mass times the number
of shifts.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {P Q : Finset ℕ} {w k y : ℕ} {v : ℕ → ℕ → ℝ}

/-- Scale each row by the reciprocal of the larger of one and its mass on `[1,y]`. -/
@[expose] public def capped (y : ℕ) (v : ℕ → ℕ → ℝ) (p n : ℕ) : ℝ :=
  v p n / max (∑ i ∈ Icc 1 y, v p i) 1

/-- With nonnegative votes the capped entries are nonnegative and at most
the original entries. -/
public lemma capped_bounds (hv : ∀ p n, 0 ≤ v p n) (y p n : ℕ) :
    0 ≤ capped y v p n ∧ capped y v p n ≤ v p n :=
  ⟨div_nonneg (hv _ _) (le_trans zero_le_one (le_max_right ..)),
    div_le_self (hv _ _) (le_max_right ..)⟩

/-- A capped row sums to at most one on `[1,y]`. Its loss there equals
the positive part of the original mass minus one. -/
public lemma sum_capped (y : ℕ) (v : ℕ → ℕ → ℝ) (p : ℕ) :
    (∑ n ∈ Icc 1 y, capped y v p n) ≤ 1 ∧
    (∑ n ∈ Icc 1 y, (v p n - capped y v p n)) =
      max ((∑ n ∈ Icc 1 y, v p n) - 1) 0 := by
  let W := ∑ n ∈ Icc 1 y, v p n
  have h : 0 < max W 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have he : ∑ n ∈ Icc 1 y, capped y v p n = W / max W 1 := by
    simp only [capped, W, sum_div]
  rw [sum_sub_distrib, he]
  refine ⟨(div_le_one h).mpr (le_max_left ..), ?_⟩
  change W - W / max W 1 = max (W - 1) 0
  rcases le_total W 1 with hw | hw
  · rw [max_eq_right hw, div_one, sub_self, max_eq_right (sub_nonpos.mpr hw)]
  · rw [max_eq_left hw, div_self (by linarith : W ≠ 0), max_eq_left (sub_nonneg.mpr hw)]

private lemma exp_cost {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    exp (-y) ≤ exp (-x) + (x - y) := by
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) (exp_pos (-y)).le
  rw [← exp_add, show -y + (y - x) = -x by ring] at h₁
  linarith [mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hy))
    (sub_nonneg.mpr h)]

private lemma score_loss (H : BoxShape P Q w k y) (hv : ∀ p n, 0 ≤ v p n) :
    ∑ q ∈ Q, (score P (offsets w k) v q - score P (offsets w k) (capped y v) q) ≤
      k * ∑ p ∈ P, max ((∑ n ∈ Icc 1 y, v p n) - 1) 0 := by
  let f (p n : ℕ) := v p n - capped y v p n
  have hf (p n : ℕ) : 0 ≤ f p n := sub_nonneg.mpr (capped_bounds hv y p n).2
  simp only [score, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [sum_comm, ← (sum_capped y v p).2]
  change ∑ j, ∑ q ∈ Q, f p (q - offsets w k j * p) ≤ k * ∑ n ∈ Icc 1 y, f p n
  refine (sum_le_card_nsmul _ _ (∑ n ∈ Icc 1 y, f p n) ?_).trans_eq (by simp)
  intro j _
  refine sum_le_sum_of_injOn (fun q => q - offsets w k j * p) ?_ ?_
    (fun _ _ => le_rfl) (fun _ _ _ => hf _ _)
  · intro q hq q' hq' he
    rw [← (H.start hp hq j).2, ← (H.start hp hq' j).2]
    exact congrArg (· + offsets w k j * p) he
  · intro n hn
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
    exact (H.start hp hq j).1

/-- For a `BoxShape`, nonnegative votes and target weights in `[0,1]`,
the weighted sum of exponentials of negative scores after capping is at
most the original sum plus `k` times the sum of the row excesses. -/
public theorem capped_miss_le (H : BoxShape P Q w k y) (hv : ∀ p n, 0 ≤ v p n)
    (J : ℕ → ℝ) (hJ : ∀ q, 0 ≤ J q ∧ J q ≤ 1) :
    (∑ q ∈ Q, J q * exp (-score P (offsets w k) (capped y v) q)) ≤
      (∑ q ∈ Q, J q * exp (-score P (offsets w k) v q)) +
        k * ∑ p ∈ P, max ((∑ n ∈ Icc 1 y, v p n) - 1) 0 := by
  refine le_trans ?_ (add_le_add le_rfl (score_loss H hv))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  have hn : 0 ≤ score P (offsets w k) (capped y v) q :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (capped_bounds hv y _ _).1
  have hu : score P (offsets w k) (capped y v) q ≤ score P (offsets w k) v q :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => (capped_bounds hv y _ _).2
  refine (mul_le_mul_of_nonneg_left (exp_cost hn hu) (hJ q).1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr hu) (hJ q).2)

end

end MathlibExt.NumberTheory.GapCover
