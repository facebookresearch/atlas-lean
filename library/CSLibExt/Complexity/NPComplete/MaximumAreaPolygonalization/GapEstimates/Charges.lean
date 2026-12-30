/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Twins

/-!
# Area contributed by a twin pair

For two small marks at grid bound `b ≥ 1000`, the rounding error of the
tilt controls the charge when the first ray is nonzero and equals the
coarse direction. When the first site is nonzero, separating the ray
term from the tilt gives the charge estimates for equal sites and for
a nonzero determinant of the first ray with the coarse direction.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates

open PartitionIntoFourCyclesPlanar (stretch)

variable {b : ℕ} {a c : Mark} {n : ℤ}

private theorem rounding_error (n : ℤ) {x : ℤ} (hx : x ≠ 0) :
    |rounded n x * x - n ^ 10| ≤ |x| := by
  have h (y : ℤ) (hy : 0 < y) : |n ^ 10 / y * y - n ^ 10| ≤ y := by
    have he := Int.ediv_mul_add_emod (n ^ 10) y
    have hl := Int.emod_nonneg (n ^ 10) hy.ne'
    have hu := Int.emod_lt_of_pos (n ^ 10) hy
    exact abs_le.mpr (by constructor <;> omega)
  unfold rounded
  split
  next hneg =>
    rw [neg_mul, ← mul_neg, abs_of_neg hneg]
    exact h _ (by omega)
  next hpos =>
    rw [abs_of_nonneg (by omega : 0 ≤ x)]
    exact h _ (by omega)

private theorem tilt_error {p : Port} (hr : Box n p.ray) (hs : |p.sign| = 1)
    (hne : p.ray ≠ (0, 0)) : |det (tilt n p) p.ray - p.sign * n ^ 10| ≤ n := by
  have h (x : ℤ) (hx : x ≠ 0) (hx' : |x| ≤ n) :
      |p.sign * (rounded n x * x - n ^ 10)| ≤ n := by
    rw [abs_mul, hs, one_mul]
    exact (rounding_error n hx).trans hx'
  unfold tilt
  split
  next h₁ =>
    have h₂ : p.ray.2 ≠ 0 := fun he => hne (Prod.ext h₁ he)
    convert h _ h₂ hr.2 using 2
    unfold det
    dsimp
    ring
  next h₁ =>
    convert h _ h₁ hr.1 using 2
    unfold det
    dsimp
    ring

private theorem charge_error (hb : 1000 ≤ b) (ha : Small b a) {i : Bool}
    {x y v : Z} {q r : ℕ} (hx : Box (scale b ^ r) (twin b a false - x))
    (hy : Box (scale b ^ r) (twin b c i - y)) (he : y - x = mul (scale b ^ q) v) :
    |charge b a c i - scale b ^ q * det (delta (scale b) a.x a.p) v| ≤
      4 * scale b ^ (102 + r) := by
  have h := (delta_bound hb ha).area (hy.sub hx)
  have hd : twin b a true - twin b a false = delta (scale b) a.x a.p := by
    simp only [twin, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel_left]
  have he' : twin b c i - y - (twin b a false - x) =
      twin b c i - twin b a false - mul (scale b ^ q) v := by rw [← he]; abel
  rw [he'] at h
  unfold charge
  rw [tri_eq_det, hd, pow_add]
  convert h using 1
  · congr 1
    simp only [det, mul, stretch, Prod.fst_sub, Prod.snd_sub]
    ring
  · ring

private theorem site_error (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c) (i : Bool) :
    |charge b a c i - scale b ^ 700 * det (delta (scale b) a.x a.p) (direction b a c)| ≤
      4 * scale b ^ 747 := by
  refine charge_error hb ha (from_site hb ha false) (from_site hb hc i) ?_
  ext <;> simp only [direction, mul, stretch, Prod.fst_sub, Prod.snd_sub, mul_sub]

private theorem ray_error (hb : 1000 ≤ b) (ha : Small b a) (hne : a.x ≠ (0, 0))
    (q : ℕ) {v : Z} (hv : Box (scale b ^ 5) v) :
    |scale b ^ q * det (delta (scale b) a.x a.p) v -
      scale b ^ (q + 100) * det a.p.ray v| ≤ 2 * scale b ^ (q + 85) := by
  have hn := scale_ge hb
  have h := (tilt_bound (n := scale b) ha.2.2.2.2.2).area hv
  have he : scale b ^ q * det (delta (scale b) a.x a.p) v -
      scale b ^ (q + 100) * det a.p.ray v =
      scale b ^ (q + 70) * det (tilt (scale b) a.p) v := by
    simp only [delta, hne, ite_false, det, mul, stretch, Prod.fst_add, Prod.snd_add, pow_add]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ scale b ^ (q + 70))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ scale b ^ (q + 70))).trans ?_
  rw [pow_add, pow_add]
  exact le_of_eq (by ring)

private theorem same (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c)
    (hne : a.x ≠ (0, 0)) (he : a.x = c.x) (i : Bool) :
    |charge b a c i - scale b ^ 740 * det a.p.ray (c.p.offset - a.p.offset)| ≤
      scale b ^ 735 := by
  have hn := scale_ge hb
  have hv : Box (scale b ^ 5) (c.p.offset - a.p.offset) := by
    have h := step hn (show 4 < 5 by decide)
    have h₀ : 0 ≤ scale b ^ 4 := by positivity
    exact (hc.2.2.1.sub ha.2.2.1).mono (by omega)
  have h₁ := charge_error (q := 640) (v := c.p.offset - a.p.offset) hb ha
    (from_offset hb ha false) (from_offset hb hc i) (by
      rw [he, add_sub_add_left_eq_sub]
      ext <;> simp only [mul, stretch, Prod.fst_sub, Prod.snd_sub, mul_sub])
  have h₂ := ray_error hb ha hne 640 hv
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change 4 * scale b ^ 605 + 2 * scale b ^ 725 ≤ scale b ^ 735
  have h := step hn (show 725 < 735 by decide)
  have h' := pow_le_pow_right₀ (a := scale b) (by omega) (show 605 ≤ 725 by decide)
  have h₀ : 0 ≤ scale b ^ 725 := by positivity
  omega

private theorem aligned (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c)
    (hne : a.p.ray ≠ (0, 0)) (he : a.p.ray = direction b a c) (i : Bool) :
    |charge b a c i - a.p.sign * scale b ^ 780| ≤ scale b ^ 775 := by
  have hn := scale_ge hb
  have h₁ := site_error hb ha hc i
  rw [← he] at h₁
  have h₂ : |scale b ^ 700 * det (delta (scale b) a.x a.p) a.p.ray -
      a.p.sign * scale b ^ 780| ≤ scale b ^ 771 := by
    have ht := tilt_error ha.2.1 ha.2.2.2.2.2 hne
    have hd : scale b ^ 700 * det (delta (scale b) a.x a.p) a.p.ray -
        a.p.sign * scale b ^ 780 =
        scale b ^ 770 * (det (tilt (scale b) a.p) a.p.ray - a.p.sign * scale b ^ 10) := by
      unfold delta
      split <;> simp only [det, mul, stretch, Prod.fst_add, Prod.snd_add] <;> ring
    rw [hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ scale b ^ 770),
      show scale b ^ 771 = scale b ^ 770 * scale b from pow_succ _ 770]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h := step hn (show 771 < 775 by decide)
  have h' := pow_le_pow_right₀ (a := scale b) (by omega) (show 747 ≤ 771 by decide)
  have h₀ : 0 ≤ scale b ^ 771 := by positivity
  omega

private theorem missed (hb : 1000 ≤ b) (ha : Small b a) (hc : Small b c)
    (hne : a.x ≠ (0, 0)) (hd : det a.p.ray (direction b a c) ≠ 0) (i : Bool) :
    scale b ^ 799 ≤ |charge b a c i| := by
  have hn := scale_ge hb
  have hv : Box (scale b ^ 5) (direction b a c) := by
    have h : scale b ≤ scale b ^ 5 := le_self_pow₀ (by omega) (by decide)
    exact ((coarse_bound hb hc.1).sub (coarse_bound hb ha.1)).mono (by omega)
  have h₁ := site_error hb ha hc i
  have h₂ := ray_error hb ha hne 700 hv
  have h₃ := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  change |charge b a c i - scale b ^ 800 * det a.p.ray (direction b a c)| ≤
    4 * scale b ^ 747 + 2 * scale b ^ 785 at h₃
  rw [abs_sub_comm] at h₃
  have h₄ := (abs_sub_abs_le_abs_sub _ _).trans h₃
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ scale b ^ 800)] at h₄
  have h₅ := le_mul_of_one_le_right (by positivity : 0 ≤ scale b ^ 800) (Int.one_le_abs hd)
  have h₆ := step hn (show 799 < 800 by decide)
  have h₇ := pow_le_pow_right₀ (a := scale b) (by omega) (show 747 ≤ 799 by decide)
  have h₈ := pow_le_pow_right₀ (a := scale b) (by omega) (show 785 ≤ 799 by decide)
  have h₀ : 0 ≤ scale b ^ 799 := by positivity
  omega

/-- At every grid bound `b ≥ 1000` the scale `b ^ 50` satisfies all seven
coordinate and determinant estimates for the perturbed drawing. -/
theorem estimates (b : ℕ) (hb : 1000 ≤ b) : Estimates b (scale b) where
  coarseBound _ := coarse_bound hb
  coarseTurn _ _ _ := coarse_turn hb
  close _ := from_site hb
  triple _ _ _ := triple hb
  same _ _ := same hb
  aligned _ _ := aligned hb
  missed _ _ := missed hb

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates
