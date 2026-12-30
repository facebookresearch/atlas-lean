/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipping the losses of normalized counts

An upper estimate can replace a loss by a smaller one, paying the missing
mean at an exceptional move. A lower estimate can use a clipped loss only
while the cut stays active. In each case the moment bound uses all moves.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace Weights

variable {Ω : Type*} [Fintype Ω] (w : Weights Ω)

/-- Clipping a nonnegative loss at a nonnegative cap `c` costs at most the mass of
one exception times `x` in the mean, provided the loss at that move is at most
`x` and every other loss is at most `c`. -/
theorem clip_mean (L : Ω → ℝ) (j : Ω) {x c : ℝ} (hc : 0 ≤ c) (hl : ∀ a, 0 ≤ L a)
    (hx : L j ≤ x) (h : ∀ a, a ≠ j → L a ≤ c) :
    w.mean L - w.mass j * x ≤ w.mean (fun a ↦ min (L a) c) := by
  classical
  rw [sub_le_iff_le_add, mean, mean]
  calc
    _ ≤ ∑ a, (w.mass a * min (L a) c + if j = a then w.mass j * x else 0) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases he : j = a
      · subst a
        simp only [↓reduceIte]
        exact le_add_of_nonneg_of_le (mul_nonneg (w.nonneg j) (le_min (hl j) hc))
          (mul_le_mul_of_nonneg_left hx (w.nonneg j))
      · simp [he, min_eq_left (h a (Ne.symm he))]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The second moment of a nonnegative loss clipped at a nonnegative cap is
bounded by that cap times the original mean. -/
theorem clip_square (L : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (hl : ∀ a, 0 ≤ L a) :
    w.mean (fun a ↦ min (L a) c ^ 2) ≤ c * w.mean L := by
  rw [← mean_mul]
  apply w.mean_mono
  intro a
  rw [pow_two]
  exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min (hl a) hc) hc

private theorem normalize {q r e : ℝ} (hq : 0 < q) (hr : 0 < r) (he : r = q * (1 - e))
    (x y : ℝ) : y / r - x / q = (e * x + (y - x)) / r := by
  field_simp
  rw [he]
  ring

/-- Let the normalizer change from `q` to `r = q * (1 - e)`, both positive. For a
count increasing by at most a gain `G ∈ [0,1]` minus a nonnegative loss `L`,
the three bounds
on the scaled jump, drift and second moment below suffice for the upper charge
estimate, at nonnegative slope and threshold increment at least `u + θ * v`. -/
theorem normalized (G L : Ω → ℝ) {q r e x θ u v b b' : ℝ} {y : Ω → ℝ}
    (hq : 0 < q) (hr : 0 < r) (he : r = q * (1 - e)) (hθ : 0 ≤ θ)
    (hg : ∀ a, 0 ≤ G a ∧ G a ≤ 1) (hl : ∀ a, 0 ≤ L a)
    (hy : ∀ a, y a - x ≤ G a - L a)
    (hj : θ * (e * x + 1) ≤ r) (hu : e * x + w.mean G - w.mean L ≤ u * r)
    (hv : 3 * ((e * x) ^ 2 + w.mean G + w.mean (fun a ↦ L a ^ 2)) ≤ v * r ^ 2)
    (hb : b + (u + θ * v) ≤ b') :
    w.mean (fun a ↦ charge θ b' (y a / r)) ≤ charge θ b (x / q) := by
  apply w.upper (fun a ↦ (e * x + G a - L a) / r) hθ _ _ _ hb
  · intro a
    rw [normalize hq hr he]
    exact div_le_div_of_nonneg_right (by linarith [hy a]) hr.le
  · intro a
    rw [← mul_div_assoc, div_le_iff₀ hr, one_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith [(hg a).2, hl a]) hθ).trans hj
  · rw [mean_div, div_le_iff₀ hr, mean_sub, mean_add, mean_const]
    exact hu
  · simp only [div_pow]
    rw [mean_div, div_le_iff₀ (pow_pos hr 2)]
    refine le_trans ?_ hv
    rw [← mean_const w ((e * x) ^ 2), ← mean_add, ← mean_add, ← mean_mul]
    apply w.mean_mono
    intro a
    nlinarith [sq_nonneg (e * x - G a), sq_nonneg (e * x + L a),
      sq_nonneg (G a + L a), (hg a).1, (hg a).2]

/-- The mixed count increases by at most a gain minus a loss. The gain
is in `[0,1]` and the
nonnegative loss of mean `e * x` is bounded by `c ≥ 0` except at move `j`, where
it is at most `x`. With positive normalizers `q` and `r = q * (1 - e)`,
nonnegative slope and the stated jump, mean, second moment and threshold
bounds, the upper charge has nonincreasing mean. The mean allowance
includes `w.mass j * x`. -/
theorem mixed (G L : Ω → ℝ) (j : Ω) {q r e x c θ u v b b' : ℝ} {y : Ω → ℝ}
    (hq : 0 < q) (hr : 0 < r) (he : r = q * (1 - e)) (hθ : 0 ≤ θ)
    (hg : ∀ a, 0 ≤ G a ∧ G a ≤ 1) (hl : ∀ a, 0 ≤ L a)
    (hy : ∀ a, y a - x ≤ G a - L a) (hm : w.mean L = e * x)
    (hc : 0 ≤ c) (hx : L j ≤ x) (hex : ∀ a, a ≠ j → L a ≤ c)
    (hj : θ * (e * x + 1) ≤ r) (hu : w.mean G + w.mass j * x ≤ u * r)
    (hv : 3 * ((e * x) ^ 2 + w.mean G + c * (e * x)) ≤ v * r ^ 2)
    (hb : b + (u + θ * v) ≤ b') :
    w.mean (fun a ↦ charge θ b' (y a / r)) ≤ charge θ b (x / q) := by
  refine w.normalized G (fun a ↦ min (L a) c) hq hr he hθ hg
    (fun a ↦ le_min (hl a) hc) (fun a ↦ (hy a).trans (sub_le_sub_left (min_le_left _ _) _))
    hj ?_ ?_ hb
  · linarith [w.clip_mean L j hc hl hx hex]
  · have h := w.clip_square L hc hl
    rw [hm] at h
    linarith

/-- Lower charge for a normalized count on an active cut. Assume the normalizers
are positive with ratio `1 - e`, the nonnegative loss has mean `e * x ≥ 0`,
and the slope and cap are nonnegative. The scaled jump and second moment obey
`hj` and `hv`, and the threshold rises by at least `θ * v`. On each move leaving
the cut active it must have been active before the move, and its actual decrease
must be bounded by both the loss and the cap. No restriction on the actual
decrease is needed when the cut becomes inactive. -/
theorem cut (L : Ω → ℝ) {q r e x c θ v b b' : ℝ} {y : Ω → ℝ}
    {P : Prop} [Decidable P] {Q : Ω → Prop} [DecidablePred Q]
    (hq : 0 < q) (hr : 0 < r) (he : r = q * (1 - e)) (hθ : 0 ≤ θ)
    (hl : ∀ a, 0 ≤ L a) (hm : w.mean L = e * x) (hc : 0 ≤ c)
    (hQ : ∀ a, Q a → P) (hy : ∀ a, Q a → x - y a ≤ L a ∧ x - y a ≤ c)
    (hj : θ * c ≤ r) (hv : 2 * ((e * x) ^ 2 + w.mean (fun a ↦ L a ^ 2)) ≤ v * r ^ 2)
    (hb : b + θ * v ≤ b') :
    w.mean (fun a ↦ if Q a then charge θ b' (-(y a / r)) else 0) ≤
      if P then charge θ b (-(x / q)) else 0 := by
  have hx : 0 ≤ e * x := by
    rw [← hm, ← w.mean_const 0]
    exact w.mean_mono hl
  refine w.guarded (fun a ↦ (min (L a) c - e * x) / r) (u := 0) (v := v) hθ ?_ ?_ ?_
    (by simpa using hb) hQ ?_
  · intro a
    rw [← mul_div_assoc, div_le_iff₀ hr, one_mul]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hx).trans (min_le_right _ _)) hθ).trans hj
  · rw [mean_div, div_le_iff₀ hr, zero_mul, mean_sub, mean_const, sub_nonpos, ← hm]
    exact w.mean_mono fun a ↦ min_le_left _ _
  · simp only [div_pow]
    rw [mean_div, div_le_iff₀ (pow_pos hr 2)]
    refine le_trans ?_ hv
    rw [← mean_const w ((e * x) ^ 2), ← mean_add, ← mean_mul]
    apply w.mean_mono
    intro a
    have hs := pow_le_pow_left₀ (le_min (hl a) hc) (min_le_left (L a) c) 2
    nlinarith [sq_nonneg (min (L a) c + e * x)]
  · intro a ha
    rw [neg_sub_neg, ← neg_sub, normalize hq hr he, ← neg_div]
    have hh := le_min (hy a ha).1 (hy a ha).2
    exact div_le_div_of_nonneg_right (by linarith) hr.le

end Weights

end MathlibExt.Combinatorics.TriangleRamseyMinimal
