/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Coarse

/-!
# Perturbations at a port

For `b ≥ 1000` and `n = scale b`, the center has a common factor of
`n ^ 500`. After removing it the offset and coarse terms still have a
factor of `n ^ 140`. The moment argument applies to triples of small
marks with pairwise distinct tags.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates

open PartitionIntoFourCyclesPlanar (stretch)

variable {b : ℕ} {a c d : Mark} {n : ℤ}

/-- For a small mark at grid bound `b ≥ 1000`, the absolute tag is at most the scale. -/
theorem tag_bound (hb : 1000 ≤ b) (ha : Small b a) : |tag b a| ≤ scale b := by
  have hi := abs_le.mp (index_bound hb ha.1)
  have h₁ := ha.2.2.2.1
  have h₂ := ha.2.2.2.2.1
  have h₃ := step (n := b) (by omega) (show 3 < 50 by decide)
  have h₄ : 0 < (b : ℤ) ^ 3 := by positivity
  unfold tag scale
  exact abs_le.mpr (by constructor <;> omega)

private theorem rounded_bound (n x : ℤ) : |rounded n x| ≤ n ^ 10 := by
  have h (y : ℤ) : |n ^ 10 / y| ≤ n ^ 10 := by
    exact (Int.abs_ediv_le_abs (n ^ 10) y).trans_eq (abs_of_nonneg (by positivity))
  unfold rounded
  split
  · rw [abs_neg]
    exact h _
  · exact h _

/-- A port with sign of absolute value one has tilt bounded by `n ^ 10`
in each coordinate, including at a zero ray. -/
theorem tilt_bound {p : Port} (hs : |p.sign| = 1) : Box (n ^ 10) (tilt n p) := by
  unfold tilt
  split
  · simp only [Box, abs_mul, hs, one_mul, abs_zero]
    exact ⟨rounded_bound _ _, by positivity⟩
  · simp only [Box, abs_mul, abs_neg, hs, one_mul, abs_zero]
    exact ⟨by positivity, rounded_bound _ _⟩

/-- For a small mark at grid bound `b ≥ 1000`, the twin displacement has
coordinate bound `n ^ 102` for `n = scale b`. -/
theorem delta_bound (hb : 1000 ≤ b) (ha : Small b a) :
    Box (scale b ^ 102) (delta (scale b) a.x a.p) := by
  have hn := scale_ge hb
  have ht : Box (scale b ^ 80) (mul (scale b ^ 70) (tilt (scale b) a.p)) := by
    rw [show scale b ^ 80 = scale b ^ 70 * scale b ^ 10 from pow_add _ 70 10]
    exact (tilt_bound ha.2.2.2.2.2).scale (by positivity)
  have hr := ha.2.1.scale (s := scale b ^ 100) (by positivity)
  rw [← pow_succ, show 100 + 1 = 101 by decide] at hr
  have h := pow_le_pow_right₀ (a := scale b) (by omega) (show 80 ≤ 101 by decide)
  have h' := step hn (show 101 < 102 by decide)
  have h₀ : 0 ≤ scale b ^ 101 := by positivity
  unfold delta
  split
  · exact ht.mono (by omega)
  · exact (hr.add ht).mono (by omega)

private theorem from_center (hb : 1000 ≤ b) (ha : Small b a) (i : Bool) :
    Box (scale b ^ 102) (twin b a i - center b a.x a.p) := by
  cases i
  · simp only [twin, Bool.false_eq_true, ite_false, sub_self, Box, Prod.fst_zero, Prod.snd_zero,
      abs_zero]
    constructor <;> positivity
  · simpa only [twin, ite_true, add_sub_cancel_left] using delta_bound hb ha

/-- For a small mark at grid bound `b ≥ 1000`, either twin differs from
`n ^ 700` times the coarse site plus `n ^ 640` times the port offset by at most
`n ^ 503` per coordinate, where `n = scale b`. -/
theorem from_offset (hb : 1000 ≤ b) (ha : Small b a) (i : Bool) :
    Box (scale b ^ 503) (twin b a i -
      (mul (scale b ^ 700) (coarse b a.x) + mul (scale b ^ 640) a.p.offset)) := by
  have hn := scale_ge hb
  have hm := (momentBox (by omega) (tag_bound hb ha)).scale (s := scale b ^ 500) (by positivity)
  rw [← pow_add] at hm
  have ht := (from_center hb ha i).add hm
  dsimp only [center, tag] at ht
  rw [← sub_sub, sub_add_cancel, show 500 + 2 = 502 by decide] at ht
  have h := step hn (show 502 < 503 by decide)
  have h' := pow_le_pow_right₀ (a := scale b) (by omega) (show 102 ≤ 502 by decide)
  have h₀ : 0 ≤ scale b ^ 502 := by positivity
  exact ht.mono (by omega)

/-- For a small mark at grid bound `b ≥ 1000`, either twin differs from
`n ^ 700` times the coarse site by at most `n ^ 645` per coordinate, where `n = scale b`. -/
theorem from_site (hb : 1000 ≤ b) (ha : Small b a) (i : Bool) :
    Box (scale b ^ 645) (twin b a i - mul (scale b ^ 700) (coarse b a.x)) := by
  have hn := scale_ge hb
  have ho := ha.2.2.1.scale (s := scale b ^ 640) (by positivity)
  rw [← pow_add, show 640 + 4 = 644 by decide] at ho
  have ht := (from_offset hb ha i).add ho
  rw [← sub_sub, sub_add_cancel] at ht
  have h := step hn (show 644 < 645 by decide)
  have h' := pow_le_pow_right₀ (a := scale b) (by omega) (show 503 ≤ 644 by decide)
  have h₀ : 0 ≤ scale b ^ 644 := by positivity
  exact ht.mono (by omega)

private theorem center_bound (hb : 1000 ≤ b) (ha : Small b a) :
    Box (scale b ^ 702) (center b a.x a.p) := by
  have hn := scale_ge hb
  have hx := (coarse_bound hb ha.1).mono (show scale b / 10 ≤ scale b by omega)
  have hy := hx.scale (s := scale b ^ 700) (by positivity)
  rw [← pow_succ, show 700 + 1 = 701 by decide] at hy
  have ht := (from_site hb ha false).add hy
  rw [sub_add_cancel] at ht
  have h := step hn (show 701 < 702 by decide)
  have h' := pow_le_pow_right₀ (a := scale b) (by omega) (show 645 ≤ 701 by decide)
  have h₀ : 0 ≤ scale b ^ 701 := by positivity
  exact ht.mono (by omega)

private theorem centers (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c) (hd : Small b d)
    (hac : tag b a ≠ tag b c) (hcd : tag b c ≠ tag b d) (hda : tag b d ≠ tag b a) :
    scale b ^ 1000 ≤ |tri (center b a.x a.p) (center b c.x c.p) (center b d.x d.p)| := by
  let n := scale b
  have hn : 1000 ≤ n := scale_ge hb
  let f (a : Mark) := mul (n ^ 60) (coarse b a.x) + a.p.offset
  let g (a : Mark) := mul (n ^ 140) (f a) + moment (tag b a)
  have he (a : Mark) : center b a.x a.p = mul (n ^ 500) (g a) := by
    ext <;> simp only [center, g, f, n, mul, stretch, tag, Prod.fst_add, Prod.snd_add] <;> ring
  have hnz : tri (g a) (g c) (g d) ≠ 0 := by
    refine shifted_ne (f a) (f c) (f d) (tag_bound hb ha) (tag_bound hb hc)
      (tag_bound hb hd) hac hcd hda ?_
    change 8 * n ^ 3 < n ^ 140
    have h := step hn (show 3 < 140 by decide)
    have h₀ : 0 < n ^ 3 := by positivity
    omega
  rw [he, he, he, tri_mul, ← pow_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ n ^ (500 * 2))]
  exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hnz)

/-- At grid bound `b ≥ 1000`, three small marks with pairwise distinct tags
give absolute doubled area at least `(scale b) ^ 999` for every choice of twins. -/
theorem triple (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c) (hd : Small b d)
    (hac : tag b a ≠ tag b c) (hcd : tag b c ≠ tag b d) (hda : tag b d ≠ tag b a)
    (i j k : Bool) :
    scale b ^ 999 ≤ |tri (twin b a i) (twin b c j) (twin b d k)| := by
  have hn := scale_ge hb
  have h := triShift (center_bound hb ha) (center_bound hb hc) (center_bound hb hd)
    (from_center hb ha i) (from_center hb hc j) (from_center hb hd k)
    (pow_le_pow_right₀ (by omega) (by decide))
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel, ← pow_add,
    show 702 + 102 = 804 by decide] at h
  have h₁ := centers hb ha hc hd hac hcd hda
  have h₂ := step hn (show 999 < 1000 by decide)
  have h₃ := pow_le_pow_right₀ (a := scale b) (by omega) (show 804 ≤ 999 by decide)
  have h₀ : 0 ≤ scale b ^ 999 := by positivity
  rw [abs_sub_comm] at h
  have h₄ := (abs_sub_abs_le_abs_sub _ _).trans h
  omega

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates
