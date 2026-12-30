/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Gaps

/-!
# Moment shifts and coarse coordinates

For three distinct integer indices in `[-r,r]`, the determinant of
the moment points is a product of three nonzero differences. If the
grid spacing exceeds `8r³`, adding the moment points to arbitrary grid
vertices prevents collinearity.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open PartitionIntoFourCyclesPlanar (stretch)
open FlipDistancePointSetTriangulation.Hardness (parabola)

variable {r s n : ℤ} {x y z : Z}

/-- A coordinate bound can be increased. -/
theorem Box.mono (hx : Box r x) (h : r ≤ s) : Box s x :=
  ⟨hx.1.trans h, hx.2.trans h⟩

/-- If two vectors have coordinate bounds `r` and `s`, their sum has bound `r + s`. -/
theorem Box.add (hx : Box r x) (hy : Box s y) : Box (r + s) (x + y) :=
  ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
    (abs_add_le _ _).trans (add_le_add hx.2 hy.2)⟩

/-- If two vectors have coordinate bounds `r` and `s`, their difference has bound `r + s`. -/
theorem Box.sub (hx : Box r x) (hy : Box s y) : Box (r + s) (x - y) :=
  ⟨(abs_sub _ _).trans (add_le_add hx.1 hy.1),
    (abs_sub _ _).trans (add_le_add hx.2 hy.2)⟩

/-- Multiplying by a nonnegative integer scales the coordinate bound by that integer. -/
theorem Box.scale (hx : Box r x) (hs : 0 ≤ s) : Box (s * r) (mul s x) := by
  simp only [Box, mul, stretch, abs_mul, abs_of_nonneg hs]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hs, mul_le_mul_of_nonneg_left hx.2 hs⟩

/-- For vectors with coordinate bounds `r` and `s`, the absolute determinant is at most `2rs`. -/
theorem Box.area (hx : Box r x) (hy : Box s y) : |det x y| ≤ 2 * (r * s) := by
  have hr := (abs_nonneg _).trans hx.1
  unfold det
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add (mul_le_mul hx.1 hy.2 (abs_nonneg _) hr)
    (mul_le_mul hx.2 hy.1 (abs_nonneg _) hr)

namespace GapEstimates

/-- For an integer `n ≥ 1000` and natural exponents `i < j`,
`1000 * n ^ i ≤ n ^ j` by `pow_le_pow_right₀` and the successor power formula. -/
theorem step (hn : 1000 ≤ n) {i j : ℕ} (h : i < j) : 1000 * n ^ i ≤ n ^ j := by
  have hn' : 1 ≤ n := by omega
  refine le_trans ?_ (pow_le_pow_right₀ hn' (Nat.succ_le_of_lt h))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (by omega) _)

/-- An index of absolute value at most `r ≥ 1` gives a moment point in the box of radius `r²`. -/
theorem momentBox {i : ℤ} (hr : 1 ≤ r) (hi : |i| ≤ r) : Box (r ^ 2) (moment i) := by
  refine ⟨hi.trans (le_self_pow₀ hr (by decide)), ?_⟩
  change |i ^ 2| ≤ _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

/-- Moving three vertices bounded by `r` by vectors bounded by `s ≤ r`
changes signed doubled area by at most `24 * (r * s)`. -/
theorem triShift {u v w : Z} (hx : Box r x) (hy : Box r y) (hz : Box r z)
    (hu : Box s u) (hv : Box s v) (hw : Box s w) (h : s ≤ r) :
    |tri (x + u) (y + v) (z + w) - tri x y z| ≤ 24 * (r * s) := by
  have he : tri (x + u) (y + v) (z + w) - tri x y z =
      det (v - u) (z + w - (x + u)) + det (y - x) (w - u) := by
    simp only [tri_eq_det, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (hv.sub hu).area ((hz.add (hw.mono h)).sub (hx.add (hu.mono h)))
  have h₂ := (hy.sub hx).area (hw.sub hu)
  exact (add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl)

/-- Perturbing arbitrary multiples of `n` by moment points of three
distinct indices in `[-r,r]` gives nonzero signed area if `8r³ < n`. -/
theorem shifted_ne (x y z : Z) {i j k : ℤ} (hi : |i| ≤ r) (hj : |j| ≤ r) (hk : |k| ≤ r)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hn : 8 * r ^ 3 < n) :
    tri (mul n x + moment i) (mul n y + moment j) (mul n z + moment k) ≠ 0 := by
  let p := (j - i) * (k - i) * (k - j)
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hki))
    (sub_ne_zero.mpr hjk.symm)
  have hsmall : |p| < n := by
    unfold p
    rw [abs_mul, abs_mul]
    have hr : 0 ≤ r + r := add_nonneg ((abs_nonneg _).trans hi) ((abs_nonneg _).trans hi)
    have h₁ := (abs_sub j i).trans (add_le_add hj hi)
    have h₂ := (abs_sub k i).trans (add_le_add hk hi)
    have h₃ := (abs_sub k j).trans (add_le_add hk hj)
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) hr) h₃
      (abs_nonneg _) (mul_nonneg hr hr)) ?_
    convert hn using 1
    ring
  intro he
  have hd : n ∣ p := by
    refine ⟨-(n * tri x y z + det (y - x) (moment k - moment i) +
      det (moment j - moment i) (z - x)), ?_⟩
    simp only [p, tri_eq_det, det, mul, stretch, moment, parabola, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] at he ⊢
    linear_combination he
  exact hsmall.not_ge (Int.le_of_dvd (abs_pos.mpr hp) ((dvd_abs _ _).mpr hd))

variable {b : ℕ}

/-- For a grid bound of at least 1000 the scale is at least 1000 by `le_self_pow₀`. -/
theorem scale_ge (hb : 1000 ≤ b) : 1000 ≤ scale b :=
  le_trans (by exact_mod_cast hb : (1000 : ℤ) ≤ b) (le_self_pow₀ (by omega) (by decide))

/-- On the grid of radius `b ≥ 1000`, the absolute index is at most `b³`. -/
theorem index_bound (hb : 1000 ≤ b) (hx : Box (b : ℤ) x) : |index b x| ≤ (b : ℤ) ^ 3 := by
  unfold index
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (b : ℤ))]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx.1 (by positivity)) hx.2).trans ?_
  have h := step (n := b) (by omega) (show 2 < 3 by decide)
  have h' : (b : ℤ) ≤ (b : ℤ) ^ 2 := le_self_pow₀ (by omega) (by decide)
  linarith only [h, h', Int.natCast_nonneg b]

private theorem shift_bound (hb : 1000 ≤ b) (hx : Box (b : ℤ) x) :
    Box ((b : ℤ) ^ 6) (moment (index b x)) := by
  have h := momentBox (one_le_pow₀ (by omega)) (index_bound hb hx)
  rwa [← pow_mul] at h

private theorem grid_bound (hx : Box (b : ℤ) x) :
    Box ((b : ℤ) ^ 41) (mul ((b : ℤ) ^ 40) x) := by
  rw [show (b : ℤ) ^ 41 = (b : ℤ) ^ 40 * b from pow_succ _ 40]
  exact hx.scale (by positivity)

/-- For `b ≥ 1000` the coarse image of the grid of radius `b` lies
in the box of radius `scale b / 10`. -/
theorem coarse_bound (hb : 1000 ≤ b) (hx : Box (b : ℤ) x) :
    Box (scale b / 10) (coarse b x) := by
  refine ((grid_bound hx).add (shift_bound hb hx)).mono ?_
  have h := step (n := b) (by omega) (show 41 < 50 by decide)
  have h' := pow_le_pow_right₀ (a := (b : ℤ)) (by omega) (show 6 ≤ 41 by decide)
  have h₀ : 0 ≤ (b : ℤ) ^ 41 := by positivity
  unfold scale
  omega

/-- Scaling three points by the same integer multiplies signed doubled area by its square. -/
theorem tri_mul (d : ℤ) (x y z : Z) :
    tri (mul d x) (mul d y) (mul d z) = d ^ 2 * tri x y z := by
  simp only [tri_eq_det, det, mul, stretch, Prod.fst_sub, Prod.snd_sub]
  ring

/-- For `b ≥ 1000`, three points in the grid of radius `b` with distinct
indices have noncollinear coarse images. Any nonzero original orientation is preserved. -/
theorem coarse_turn (hb : 1000 ≤ b) (hx : Box (b : ℤ) x) (hy : Box (b : ℤ) y)
    (hz : Box (b : ℤ) z) (hxy : index b x ≠ index b y) (hyz : index b y ≠ index b z)
    (hzx : index b z ≠ index b x) :
    let d := tri (coarse b x) (coarse b y) (coarse b z)
    d ≠ 0 ∧ (tri x y z ≠ 0 → 0 < tri x y z * d) := by
  have hb' : (1000 : ℤ) ≤ b := by omega
  refine ⟨shifted_ne x y z (index_bound hb hx) (index_bound hb hy) (index_bound hb hz)
    hxy hyz hzx ?_, ?_⟩
  · rw [← pow_mul]
    have h := step hb' (show 9 < 40 by decide)
    have h₀ : 0 < (b : ℤ) ^ 9 := by positivity
    norm_num
    omega
  · intro hne
    have h := triShift (grid_bound hx) (grid_bound hy) (grid_bound hz)
      (shift_bound hb hx) (shift_bound hb hy) (shift_bound hb hz)
      (pow_le_pow_right₀ (by omega) (by decide))
    rw [tri_mul, ← pow_mul, ← pow_add] at h
    change |tri (coarse b x) (coarse b y) (coarse b z) - (b : ℤ) ^ 80 * tri x y z| ≤
      24 * (b : ℤ) ^ 47 at h
    have h₁ := step hb' (show 47 < 80 by decide)
    have h₂ : 0 < (b : ℤ) ^ 47 := by positivity
    have h₃ : 0 ≤ (b : ℤ) ^ 80 := by positivity
    obtain ⟨hl, hu⟩ := abs_le.mp h
    rcases lt_or_gt_of_ne hne with ht | ht
    · have ha := mul_le_mul_of_nonneg_left (show tri x y z ≤ -1 by omega) h₃
      exact mul_pos_of_neg_of_neg ht (by omega)
    · have ha := mul_le_mul_of_nonneg_left (show 1 ≤ tri x y z by omega) h₃
      exact mul_pos ht (by omega)

end GapEstimates

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
