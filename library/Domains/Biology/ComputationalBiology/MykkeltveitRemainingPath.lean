/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Remaining path length of Mykkeltveit sets

The two bounds concern walks of **vertices**. Both use the first Fourier coefficient `P` of
successive windows, but in different ways.

* For the lower bound, start with a sequence of real letter frequencies decreasing linearly
  with slope `-1024/w²`. Each window has the same ideal Fourier coefficient: its constant term
  sums to zero, and its linear term has imaginary part at least `32`. Round the **partial sums**
  of the frequencies down, then take differences. This gives binary letters and, by summation by
  parts, changes a window's coefficient by at most `10`. All these windows avoid the set,
  for odd and even `w` alike.
* For the upper bound, restrict to one of the two halves of the walk on which `Im P` has one
  sign, reflecting if necessary. Write `θ = 2π/w`, `Y = Im P / sin θ`, and let `X` be the real
  part of the weight-in embedding plus `(1 - cos θ) Y` and an integer translation. Each step
  satisfies `Y' - Y = k - X` for an integer `k` and `X' - X = 2(1 - cos θ) Y'`. Thus `X` is
  nondecreasing. Split its range into cells of width `1/(2w)`. In one cell, the sum of the
  heights after the first vertex is at most `w`. Away from the integers, the fractional drift
  in a suitable number of steps stays bounded away from every integer, so paired endpoints
  spend a fixed amount of this height budget. Adjacent to an integer, use instead that `w`
  consecutive vertices of constant weight would visit a whole rotation orbit. This gives
  `O(w)` vertices per ordinary cell and `O(w²)` per exceptional cell. There are `O(w)`
  ordinary cells and only two exceptional ones per unit interval, and `O(σw)` intervals.

The modified Fourier and weight-in embeddings are those of Zheng, Kingsford and Marçais; the
counting and rounding arguments below do not require a choice of representative at the origin.

## References

* [H. Zheng, C. Kingsford and G. Marçais, *Lower Density Selection Schemes via Small Universal
  Hitting Sets with Short Remaining Path Length* (§2.2.3, Theorem 3;
  §§3.3–3.5)][zheng2021lowerdensity].
-/

namespace WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted

open Finset MetaMathlibExt MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

/-! ### A quadratic avoiding walk -/

-- Rewrite the modified embedding's root in the form used by Mathlib's geometric sum.
private lemma primitive_unitRoot {w : ℕ} (hw : 0 < w) : IsPrimitiveRoot (unitRoot w) w := by
  have he : unitRoot w = Complex.exp (2 * Real.pi * Complex.I / w) := by
    unfold unitRoot
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp _ hw.ne'

-- Telescoping identity for the weighted geometric sum, valid for any `r`.
private lemma weighted_sum_mul_sub_one (r : ℂ) (n : ℕ) :
    (r - 1) * ∑ j ∈ range n, (j : ℂ) * r ^ (j + 1)
      = n * r ^ (n + 1) - r ^ 2 * ∑ j ∈ range n, r ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

-- The imaginary part of the first moment is `-w cos(π/w) / (2 sin(π/w))`.
private lemma first_moment_im_le (w : ℕ) (hw : 8 ≤ w) :
    (∑ j ∈ range w, (j : ℂ) * unitRoot w ^ (j + 1)).im ≤ -(w : ℝ) ^ 2 / 32 := by
  unfold unitRoot
  set θ : ℝ := 2 * Real.pi / w with hθ
  set φ : ℝ := Real.pi / w with hφ
  set r : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hr
  set S : ℂ := ∑ j ∈ Finset.range w, (j : ℂ) * r ^ (j + 1) with hS
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hw8 : (8 : ℝ) ≤ w := by exact_mod_cast hw
  have hθφ : θ = 2 * φ := by rw [hθ, hφ]; ring
  have hφpos : 0 < φ := div_pos Real.pi_pos hwpos
  have hφle : φ ≤ 1 / 2 := by
    rw [hφ, div_le_iff₀ hwpos]
    linarith [Real.pi_le_four]
  -- Real and imaginary parts of `r`.
  have hre : r.re = Real.cos θ := by rw [hr, Complex.exp_ofReal_mul_I_re]
  have him : r.im = Real.sin θ := by rw [hr, Complex.exp_ofReal_mul_I_im]
  have hprim : IsPrimitiveRoot r w := primitive_unitRoot (by omega)
  -- Elementary trigonometric facts about `φ = π / w`.
  have hsinφ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφpos (by linarith [Real.two_le_pi])
  have hcosφ : 1 / 2 ≤ Real.cos φ := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ)
    nlinarith
  have hsinθ : Real.sin θ = 2 * Real.sin φ * Real.cos φ := by rw [hθφ, Real.sin_two_mul]
  have hcosθ : Real.cos θ = 2 * Real.cos φ ^ 2 - 1 := by rw [hθφ, Real.cos_two_mul]
  -- Geometric moment: `(r - 1) * S = w * r`, i.e. `S = w * r / (r - 1)`.
  have key : (r - 1) * S = w * r := by
    rw [hS, weighted_sum_mul_sub_one, hprim.geom_sum_eq_zero (by omega), pow_succ,
      hprim.pow_eq_one]
    ring
  have e1 := congrArg Complex.re key
  have e2 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.natCast_re, Complex.natCast_im, hre, him] at e1 e2
  -- Solve the 2x2 linear system for `S.im`.
  have hb : S.im * ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) = -(w * Real.sin θ) := by
    linear_combination (Real.cos θ - 1) * e2 - Real.sin θ * e1
  rw [hsinθ, hcosθ] at hb
  -- Hence `S.im * (2 sin φ) = -(w cos φ)`, i.e. `S.im = -w cos φ / (2 sin φ)`.
  have hb4 : S.im * (2 * Real.sin φ) * (2 * Real.sin φ)
      = -(w * Real.cos φ) * (2 * Real.sin φ) := by
    linear_combination hb - 4 * S.im * (Real.cos φ ^ 2 - 1) * Real.sin_sq_add_cos_sq φ
  have hb2 : S.im * (2 * Real.sin φ) = -(w * Real.cos φ) :=
    mul_right_cancel₀ (by positivity) hb4
  -- `S.im < 0`.
  have hneg : S.im < 0 := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have h1 := mul_nonneg hcon (by positivity : (0 : ℝ) ≤ 2 * Real.sin φ)
    have h2 := mul_pos hwpos (by linarith : (0 : ℝ) < Real.cos φ)
    linarith
  -- `w * sin φ ≤ w * φ = π`.
  have hwsin : (w : ℝ) * Real.sin φ ≤ Real.pi := by
    have h1 : (w : ℝ) * φ = Real.pi := by rw [hφ]; field_simp
    have h2 := mul_le_mul_of_nonneg_left (Real.sin_le hφpos.le) hwpos.le
    linarith
  have h1 : S.im * Real.pi ≤ S.im * ((w : ℝ) * Real.sin φ) :=
    mul_le_mul_of_nonpos_left hwsin hneg.le
  have h2 : S.im * 4 ≤ S.im * Real.pi := mul_le_mul_of_nonpos_left Real.pi_le_four hneg.le
  have h3 : (w : ℝ) * w * (1 / 2) ≤ (w : ℝ) * w * Real.cos φ :=
    mul_le_mul_of_nonneg_left hcosφ (by positivity)
  have h4 : S.im * ((w : ℝ) * Real.sin φ) * 2 = -((w : ℝ) * w * Real.cos φ) := by
    linear_combination (w : ℝ) * hb2
  nlinarith

-- Summation by parts moves the discrete derivative from the error to the root of unity.
private lemma sum_diff_mul_pow (r : ℂ) (e : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range n, (e (j + 1) - e j) * r ^ (j + 1) =
      e n * r ^ n - e 0 + (1 - r) * ∑ j ∈ range n, e j * r ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ, pow_succ]; ring

-- Each error term is at most one, and consecutive powers are only `2 π / w` apart.
private lemma norm_rounding_sum {w : ℕ} (hw : 0 < w) (e : ℕ → ℂ) (he : ∀ j, ‖e j‖ ≤ 1) :
    ‖∑ j ∈ range w, (e (j + 1) - e j) * unitRoot w ^ (j + 1)‖ ≤ 10 := by
  have hr : ‖unitRoot w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp (i : ℕ) : ‖e i * unitRoot w ^ i‖ ≤ 1 := by simpa [norm_mul, hr] using he i
  have hs := (norm_sum_le _ (fun i => e i * unitRoot w ^ i)).trans
    (Finset.sum_le_sum (s := range w) (fun i _ => hp i))
  have hr1 : ‖1 - unitRoot w‖ ≤ 2 * Real.pi / w := by
    rw [norm_sub_rev, unitRoot, mul_comm _ Complex.I]
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * Real.pi / (w : ℝ) by positivity)]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi / w))
  rw [sum_diff_mul_pow]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_of_eq (norm_mul _ _))).trans
  have hprod := mul_le_mul hr1 (show ‖∑ i ∈ range w, e i * unitRoot w ^ i‖ ≤ w by simpa using hs)
    (norm_nonneg _) (by positivity)
  have h : 2 * Real.pi / (w : ℝ) * w = 2 * Real.pi := by field_simp
  linarith [hp w, he 0, Real.pi_lt_four]

-- The constant term in a window has zero Fourier coefficient.
private lemma sum_unitRoot_pow_succ {w : ℕ} (hw : 1 < w) :
    ∑ j ∈ range w, unitRoot w ^ (j + 1) = 0 := by
  simp_rw [pow_succ]
  rw [← sum_mul, (primitive_unitRoot (by omega)).geom_sum_eq_zero hw, zero_mul]

-- Rounding the cumulative frequency creates a binary sequence wherever its slope is in [0, 1].
private noncomputable def roundedBit {σ : ℕ} (hs : 2 ≤ σ) (F : ℕ → ℝ) (n : ℕ) : Fin σ :=
  if ⌊F n⌋ < ⌊F (n + 1)⌋ then ⟨1, by omega⟩ else ⟨0, by omega⟩

-- On the working interval the bit is exactly the discrete derivative of the rounded primitive.
private lemma roundedBit_val {σ : ℕ} (hs : 2 ≤ σ) (F : ℕ → ℝ) (n : ℕ)
    (hl : F n ≤ F (n + 1)) (hu : F (n + 1) ≤ F n + 1) :
    ((roundedBit hs F n : ℕ) : ℂ) = (⌊F (n + 1)⌋ : ℂ) - (⌊F n⌋ : ℂ) := by
  have hle := Int.floor_mono hl
  have hge := Int.floor_mono hu
  rw [Int.floor_add_one] at hge
  unfold roundedBit
  split_ifs with h
  · simp only [Nat.cast_one]
    exact_mod_cast (show (1 : ℤ) = ⌊F (n + 1)⌋ - ⌊F n⌋ by omega)
  · simp only [Nat.cast_zero]
    exact_mod_cast (show (0 : ℤ) = ⌊F (n + 1)⌋ - ⌊F n⌋ by omega)

-- The linear slope determines the ideal Fourier coefficient; rounding costs at most ten.
private lemma rounded_window {w σ : ℕ} (hw : 1 < w) (hs : 2 ≤ σ) (t : ℕ)
    (q : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F (n + 1) - F n = 1 - q * n)
    (hslope : ∀ j < w, 0 ≤ 1 - q * (t + j : ℕ) ∧ 1 - q * (t + j : ℕ) ≤ 1) :
    ‖mykkeltveitPosition (fun j : Fin w => roundedBit hs F (t + j)) +
      (q : ℂ) * ∑ j ∈ range w, (j : ℂ) * unitRoot w ^ (j + 1)‖ ≤ 10 := by
  let e (j : ℕ) : ℂ := ((⌊F (t + j)⌋ : ℝ) - F (t + j) : ℝ)
  have he (j : ℕ) : ‖e j‖ ≤ 1 := by
    rw [show e j = (((⌊F (t + j)⌋ : ℝ) - F (t + j) : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le (F (t + j)), Int.lt_floor_add_one (F (t + j))]
  have hz (j : ℕ) (hj : j < w) : ((roundedBit hs F (t + j) : ℕ) : ℂ) =
      (e (j + 1) - e j) + ((1 - q * t : ℝ) : ℂ) - (q : ℂ) * j := by
    obtain ⟨hl, hu⟩ := hslope j hj
    have hd := hF (t + j)
    rw [roundedBit_val hs F _ (by linarith) (by linarith)]
    dsimp [e]
    rw [← Nat.add_assoc]
    push_cast
    have hdc := congrArg (fun x : ℝ => (x : ℂ)) hd
    push_cast at hdc
    linear_combination hdc
  unfold mykkeltveitPosition
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ((roundedBit hs F (t + j) : ℕ) : ℂ) * unitRoot w ^ (j + 1))]
  simp_rw [sum_congr rfl (fun j hj => congrArg (· * unitRoot w ^ (j + 1)) (hz j (mem_range.1 hj))),
    sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum,
    sum_unitRoot_pow_succ hw, mul_zero, add_zero, sub_add_cancel]
  exact norm_rounding_sum (by omega) e he

-- A binary walk of quadratic length, obtained by rounding a decreasing affine profile.
private lemma lower_bound {w σ : ℕ} (hw : 4096 ≤ w) (hs : 2 ≤ σ)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) :
    ∃ l : ℕ, (1 / 4096 : ℝ) * (w : ℝ) ^ 2 ≤ l ∧ ¬ HitsWalks M l := by
  have hmom := first_moment_im_le w (by omega)
  let q : ℝ := 1024 / (w : ℝ) ^ 2
  let F (n : ℕ) : ℝ := n - q * n * (n - (1 : ℝ)) / 2
  let l : ℕ := ⌊(w : ℝ) ^ 2 / 2048⌋₊
  have hw' : (4096 : ℝ) ≤ w := by exact_mod_cast hw
  have hww : (4096 : ℝ) * w ≤ (w : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hw') (show 0 ≤ (w : ℝ) by positivity)]
  have hq : 0 < q := by dsimp [q]; positivity
  have hl := Nat.floor_le (show 0 ≤ (w : ℝ) ^ 2 / 2048 by positivity)
  have hl' := Nat.lt_floor_add_one ((w : ℝ) ^ 2 / 2048)
  have hqeq : q * (w : ℝ) ^ 2 = 1024 := by dsimp [q]; field_simp
  have hF (n : ℕ) : F (n + 1) - F n = 1 - q * n := by dsimp [F]; push_cast; ring
  let v (i : Fin l) (j : Fin w) := roundedBit hs F (i + j : ℕ)
  refine ⟨l, by dsimp [l]; linarith, fun hh => ?_⟩
  obtain ⟨i, hi⟩ := hh v (fun _ _ _ _ => congrArg (roundedBit hs F) (by dsimp; omega))
  have ht : (i : ℝ) ≤ (w : ℝ) ^ 2 / 2048 :=
    (show (i : ℝ) ≤ (l : ℝ) by exact_mod_cast i.isLt.le).trans hl
  have hb (j : ℕ) (hj : j < w) :
      0 ≤ 1 - q * (i + j : ℕ) ∧ 1 - q * (i + j : ℕ) ≤ 1 := by
    have hj' : (j : ℝ) ≤ w := by exact_mod_cast hj.le
    have hsum : (i : ℝ) + j ≤ (w : ℝ) ^ 2 / 1024 := by linarith
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hsum hq.le]
    · nlinarith [mul_nonneg hq.le (show 0 ≤ (i : ℝ) + j by positivity)]
  have h := rounded_window (by omega : 1 < w) hs i q F hF hb
  change ‖mykkeltveitPosition (v i) + _‖ ≤ _ at h
  have him := (abs_le.1 ((Complex.abs_im_le_norm _).trans h)).1
  rw [Complex.add_im, Complex.im_ofReal_mul] at him
  have hpos : 0 < (mykkeltveitPosition (v i)).im := by
    nlinarith [mul_le_mul_of_nonneg_left hmom hq.le]
  have hn : mykkeltveitPosition (v i) ≠ 0 := fun h0 => by simp [h0] at hpos
  rcases (hM.2 _ hn).1 hi with h | h <;> linarith [h.1]

/-! ### From words to planar trajectories -/

-- Integer weight determines the center of rotation of the translated Fourier coefficient.
private def weight {w σ : ℕ} (x : Fin w → Fin σ) : ℤ := ∑ i, (x i : ℕ)

-- Rotation preserves the sum of letters; a successor changes it only at the final position.
private lemma step_position {w σ : ℕ} (hw : 0 < w) {x y : Fin w → Fin σ}
    (h : IsDeBruijnArc x y) :
    mykkeltveitPosition y = (unitRoot w)⁻¹ * mykkeltveitPosition x +
      ((weight y - weight x : ℤ) : ℂ) ∧ (weight y = weight x → y = rotateLeft x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let a := y (Fin.last k)
  have hy : y = successor x a := by
    funext i
    unfold successor
    split_ifs with hi
    · exact h i hi
    · exact congrArg y (Fin.ext (by dsimp; omega))
  have hrot : ∀ i : Fin k, rotateLeft x i.castSucc = x i.succ := fun i => by
    simp [rotateLeft]
  have hy' : ∀ i : Fin k, y i.castSucc = x i.succ := fun i => h i.castSucc (by simp)
  have hlast : rotateLeft x (Fin.last k) = x 0 := by simp [rotateLeft]
  have hweight : weight y - weight x = (a : ℕ) - ((x 0 : ℕ) : ℤ) := by
    have hsum : weight (rotateLeft x) = weight x :=
      Equiv.sum_comp (finRotate (k + 1)) (fun i => ((x i : ℕ) : ℤ))
    rw [← hsum, weight, weight, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hy', hrot, hlast, a]; abel
  constructor
  · rw [hy, mykkeltveitPosition_successor hw, ← hy, hweight,
      ← unitRoot_mul_mykkeltveitPosition_rotateLeft hw x, ← mul_assoc,
      inv_mul_cancel₀ (show unitRoot (k + 1) ≠ 0 from Complex.exp_ne_zero _), one_mul]
    push_cast
    rfl
  · intro hwt
    have ha : a = x 0 := by
      apply Fin.ext
      omega
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ha.trans hlast.symm
    · rw [hy', hrot]

-- Constant weight over a full turn forces the walk through the representative of its orbit.
private lemma weight_changes {w σ N : ℕ} (hw : 3 ≤ w) (v : ℕ → Fin w → Fin σ)
    (hv : ∀ i < N, IsDeBruijnArc (v i) (v (i + 1))) {M : Set (Fin w → Fin σ)}
    (hM : IsMykkeltveitSet M) (hav : ∀ i ≤ N, v i ∉ M) (b : ℕ) (hb : b + w ≤ N + 1) (t : ℤ) :
    ∃ i, b ≤ i ∧ i < b + w ∧ weight (v i) ≠ t := by
  by_contra! hn
  have hrot (j) (hj : j + 1 < w) : v (b + j + 1) = rotateLeft (v (b + j)) :=
    (step_position (by omega) (hv _ (by omega))).2
      ((hn _ (by omega) (by omega)).trans (hn _ (by omega) (by omega)).symm)
  have heq (j : ℕ) (hj : j < w) : v (b + j) = v b ∘ ⇑(finRotate w ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, hrot j hj, ih (by omega), pow_succ]; rfl
  obtain ⟨y, ⟨hy, hm⟩, -⟩ := hM.existsUnique_mem_orbit hw (v b)
  rw [tupleRotationOrbit_eq_shifts (by omega)] at hy
  obtain ⟨j, hj, he⟩ := hy
  apply hav (b + j) (by omega)
  rw [heq j hj]
  have hpow (n : ℕ) (i : Fin w) : ((finRotate w ^ n) i : ℕ) = (i.val + n) % w := by
    have : NeZero w := ⟨by omega⟩
    induction n with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
        Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  rwa [show v b ∘ ⇑(finRotate w ^ j) = y from funext fun i =>
    (congrArg (v b) (Fin.ext (hpow j i))).trans (he i).symm]

-- Dividing the height by the sine of a step makes the weight appear as an integer increment.
private lemma step_trig {w : ℕ} (hw : 8 ≤ w) :
    let θ := 2 * Real.pi / w
    0 < Real.sin θ ∧ 1 - Real.cos θ ≤ Real.sin θ ∧
      8 ≤ (2 * (1 - Real.cos θ)) * (w : ℝ) ^ 2 := by
  dsimp only
  let φ := Real.pi / w
  have hw' : (8 : ℝ) ≤ w := by exact_mod_cast hw
  have hwp : 0 < (w : ℝ) := by positivity
  have hφ : 0 < φ := by dsimp [φ]; positivity
  have hφ' : φ ≤ Real.pi / 8 := by dsimp [φ]; gcongr
  have hθ : 2 * Real.pi / w = 2 * φ := by dsimp [φ]; ring
  rw [hθ]
  have hpi := Real.pi_pos
  have hs := Real.mul_le_sin hφ.le (by linarith : φ ≤ Real.pi / 2)
  have hs' : 2 ≤ Real.sin φ * w := by
    have h := mul_le_mul_of_nonneg_right hs hwp.le
    dsimp [φ] at h
    rwa [show 2 / Real.pi * (Real.pi / (w : ℝ)) * w = 2 by field_simp] at h
  have h₀ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith)
  have hsc : Real.sin φ ≤ Real.cos φ := by
    rw [← Real.sin_pi_div_two_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  have hcos : 1 - Real.cos (2 * φ) = 2 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_, ?_⟩
  · rw [Real.sin_two_mul, hcos]; nlinarith [mul_le_mul_of_nonneg_left hsc h₀]
  · rw [hcos]
    nlinarith [sq_nonneg (Real.sin φ * w - 2)]

-- In these coordinates, each step is a vertical change by an integer minus X and a horizontal
-- change proportional to the new height. Reflection through the origin handles the lower half.
private lemma normalized_step {w : ℕ} (hw : 8 ≤ w) {z z' : ℂ} {m m' : ℤ}
    (h : z' = (unitRoot w)⁻¹ * z + ((m' - m : ℤ) : ℂ)) (b : ℤ) :
    let θ := 2 * Real.pi / w
    let y := z.im / Real.sin θ
    let y' := z'.im / Real.sin θ
    let x := z.re - m + (1 - Real.cos θ) * y + b
    let x' := z'.re - m' + (1 - Real.cos θ) * y' + b
    y' = y - x + (b - m) ∧ x' = x + (2 * (1 - Real.cos θ)) * y' := by
  let θ := 2 * Real.pi / w
  change _ ∧ _
  have hs : 0 < Real.sin θ := (step_trig hw).1
  obtain ⟨hr, hi⟩ : z'.re = Real.cos θ * z.re + Real.sin θ * z.im + (m' - m) ∧
      z'.im = Real.cos θ * z.im - Real.sin θ * z.re := by
    have hh : (unitRoot w)⁻¹ = Complex.exp ((-θ : ℝ) * Complex.I) := by
      rw [unitRoot, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
    rw [h, hh]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Int.cast_sub, Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im]
    constructor <;> ring
  change z'.im / Real.sin θ = z.im / Real.sin θ -
    (z.re - m + (1 - Real.cos θ) * (z.im / Real.sin θ) + b) + (b - m) ∧
    z'.re - m' + (1 - Real.cos θ) * (z'.im / Real.sin θ) + b =
      z.re - m + (1 - Real.cos θ) * (z.im / Real.sin θ) + b +
        2 * (1 - Real.cos θ) * (z'.im / Real.sin θ)
  rw [hr, hi]
  constructor <;> field_simp [hs.ne']
  · ring
  · linear_combination z.im * Real.sin_sq_add_cos_sq θ

-- The horizontal coordinate increases by a fixed multiple of the next height. The vertical
-- increment is an integer minus the current horizontal coordinate.
private structure Track (w N S : ℕ) where
  x : ℕ → ℝ
  y : ℕ → ℝ
  k : ℕ → ℤ
  a : ℝ
  rate : 8 ≤ a * (w : ℝ) ^ 2
  horizontal : ∀ i < N, x (i + 1) - x i = a * y (i + 1)
  vertical : ∀ i < N, y (i + 1) - y i = k i - x i
  nonneg : ∀ i ≤ N, 0 ≤ y i
  span : ∀ i ≤ N, 0 ≤ x i ∧ x i < S
  changes : ∀ b, b + w ≤ N + 1 → ∀ t : ℤ, ∃ i, b ≤ i ∧ i < b + w ∧ k i ≠ t

-- The positive and negative portions of a walk have the same coordinate description after
-- choosing the sign of both the embedding and the weight.
private lemma track_of_walk {σ w N : ℕ} (hw : 8 ≤ w) (v : ℕ → Fin w → Fin σ)
    (hv : ∀ i < N, IsDeBruijnArc (v i) (v (i + 1))) {M : Set (Fin w → Fin σ)}
    (hM : IsMykkeltveitSet M) (hav : ∀ i ≤ N, v i ∉ M) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hsign : ∀ i ≤ N, 0 ≤ s * (mykkeltveitPosition (v i)).im) :
    Nonempty (Track w N (6 * (w * σ) + 1)) := by
  let θ := 2 * Real.pi / w
  let z (i : ℕ) := (s : ℂ) * mykkeltveitPosition (v i)
  let m (i : ℕ) := s * weight (v i)
  let b : ℤ := 3 * (w * σ : ℕ)
  let y (i : ℕ) := (z i).im / Real.sin θ
  let x (i : ℕ) := (z i).re - m i + (1 - Real.cos θ) * y i + b
  obtain ⟨hsin, hcos, hrate⟩ := step_trig hw
  have hstep (i : ℕ) (hi : i < N) := (step_position (by omega) (hv i hi)).1
  have hturn (i : ℕ) (hi : i < N) :
      z (i + 1) = (unitRoot w)⁻¹ * z i + ((m (i + 1) - m i : ℤ) : ℂ) := by
    dsimp [z, m]
    rw [hstep i hi]; push_cast; ring
  have hxy (i : ℕ) (hi : i < N) := normalized_step hw (hturn i hi) b
  have hpos (i : ℕ) (hi : i ≤ N) : 0 ≤ y i := by
    apply div_nonneg _ hsin.le
    simpa [z, Complex.mul_im] using hsign i hi
  refine ⟨⟨x, y, fun i => b - m i, _, hrate, fun i hi => ?_, fun i hi => ?_, hpos, ?_, ?_⟩⟩
  · exact sub_eq_iff_eq_add.2 ((hxy i hi).2.trans (add_comm _ _))
  · have h := (hxy i hi).1
    change y (i + 1) = y i - x i + (_ - _) at h
    push_cast; linarith
  · intro i hi
    have hz : ‖z i‖ ≤ (w : ℝ) * σ := by
      have hr : ‖unitRoot w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have h1 : ‖mykkeltveitPosition (v i)‖ ≤ ∑ _j : Fin w, (σ : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => by simp [hr])
      rcases hs with rfl | rfl <;> simpa [z, mul_comm] using h1
    have hm₀ : (0 : ℤ) ≤ weight (v i) := sum_nonneg (fun j _ => by positivity)
    have hm₁ : weight (v i) ≤ ((w * σ : ℕ) : ℤ) := by
      calc _ ≤ ∑ _j : Fin w, (σ : ℤ) := sum_le_sum fun j _ => by exact_mod_cast (v i j).isLt.le
           _ = _ := by simp
    have hm : |((m i : ℤ) : ℝ)| ≤ (w : ℝ) * σ := by
      have h : |weight (v i)| ≤ ((w * σ : ℕ) : ℤ) := by simpa [abs_of_nonneg hm₀] using hm₁
      rcases hs with rfl | rfl <;> dsimp [m] <;> norm_cast <;> simpa using h
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    have him := (Complex.im_le_norm _).trans hz
    have hy₀ : 0 ≤ (1 - Real.cos θ) * y i :=
      mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (hpos i hi)
    have hy₁ := mul_le_mul_of_nonneg_right hcos (hpos i hi)
    have hY : Real.sin θ * y i = (z i).im := by
      dsimp [y]; field_simp [show Real.sin θ ≠ 0 from hsin.ne']
    change _ ≤ Real.sin θ * y i at hy₁
    rw [hY] at hy₁
    dsimp [x, b]; push_cast
    obtain ⟨hmL, hmU⟩ := abs_le.1 hm
    constructor <;> linarith
  · intro i hi t
    obtain ⟨j, hj, hj', hne⟩ := weight_changes (by omega) v hv hM hav i hi (s * (b - t))
    refine ⟨j, hj, hj', fun h => hne ?_⟩
    rcases hs with rfl | rfl <;> simp [m] at h ⊢ <;> omega

/-! ### Counting steps within a horizontal cell -/

-- A cell consists of consecutive real values in one of the subdivisions of [j,j+1].
-- Reflect the right half so that the distance to the closer endpoint is always nonnegative.
private lemma cell_coordinates {w : ℕ} (hw : 0 < w) (p : ℕ) :
    ∃ (t s : ℤ) (q : ℕ), (s = 1 ∨ s = -1) ∧ q < w ∧
      (q = 0 ↔ p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1) ∧
      ∀ x : ℝ, p ≤ (2 * w : ℝ) * x → (2 * w : ℝ) * x ≤ p + 1 →
        (q : ℝ) ≤ (2 * w : ℝ) * (s * (x - t)) ∧ (2 * w : ℝ) * (s * (x - t)) ≤ q + 1 := by
  let j := p / (2 * w)
  let r := p % (2 * w)
  have hr : r < 2 * w := Nat.mod_lt _ (by positivity)
  have he : (2 * w : ℝ) * j + r = p := by exact_mod_cast Nat.div_add_mod p (2 * w)
  by_cases h : r < w
  · refine ⟨j, 1, r, Or.inl rfl, h, ?_, ?_⟩
    · dsimp [r] at *; omega
    · intro x hl hu; push_cast; constructor <;> linarith
  · refine ⟨(j : ℤ) + 1, -1, 2 * w - 1 - r, Or.inr rfl, by omega, ?_, ?_⟩
    · dsimp [r] at *; omega
    · intro x hl hu
      rw [Nat.cast_sub (show r ≤ 2 * w - 1 by omega), Nat.cast_sub (show 1 ≤ 2 * w by omega)]
      push_cast
      constructor <;> nlinarith

-- Moving horizontally within one cell spends at most w units of total height. Discard the
-- first vertex: the height there was paid for by the step from the preceding cell.
private lemma height_budget {w N S : ℕ} (hw : 0 < w) (P : Track w N S) {b n p : ℕ}
    (hb : b + n + 1 ≤ N) (hl : (p : ℝ) ≤ 2 * w * P.x b)
    (hu : (2 * w : ℝ) * P.x (b + n + 1) ≤ p + 1) :
    ∑ i ∈ range (n + 1), P.y (b + 1 + i) ≤ (w : ℝ) := by
  have htel := sum_range_sub (fun i => P.x (b + i)) (n + 1)
  have hsum : P.a * ∑ i ∈ range (n + 1), P.y (b + 1 + i) = P.x (b + n + 1) - P.x b := by
    rw [mul_sum]
    calc
      _ = ∑ i ∈ range (n + 1), (P.x (b + (i + 1)) - P.x (b + i)) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.1 hi
        rw [show b + 1 + i = b + i + 1 by omega, ← P.horizontal (b + i) (by omega), Nat.add_assoc]
      _ = _ := htel
  have ha := P.rate
  have hwp : 0 < (w : ℝ) := by exact_mod_cast hw
  have hbig : 8 ≤ P.a * (w : ℝ) ^ 2 := ha
  by_contra! hsmall
  have hap : 0 < P.a := by
    by_contra! hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (w : ℝ))]
  have hprod := mul_lt_mul_of_pos_left hsmall (mul_pos hwp hap)
  nlinarith only [hprod, hbig, hu, hl, congrArg (fun z : ℝ => (w : ℝ) * z) hsum]

-- Restricting a trajectory to a subinterval preserves the coordinate equations.
private def subTrack {w N S : ℕ} (P : Track w N S) (b l : ℕ) (hl : b + l ≤ N) : Track w l S where
  x i := P.x (b + i)
  y i := P.y (b + i)
  k i := P.k (b + i)
  a := P.a
  rate := P.rate
  horizontal i hi := P.horizontal (b + i) (by omega)
  vertical i hi := P.vertical (b + i) (by omega)
  nonneg i hi := P.nonneg _ (by omega)
  span i hi := P.span _ (by omega)
  changes i hi t := by
    obtain ⟨j, hj, hj', hn⟩ := P.changes (b + i) (by omega) t
    exact ⟨j - b, by omega, by omega, by rwa [show b + (j - b) = j by omega]⟩

-- On a cell abutting an integer, every run of w vertices includes an off-center rotation.
-- Such a step costs at least one half unit of height, since its rotation index is an integer.
private lemma away_cost {w n S : ℕ} (P : Track w n S) (t s : ℤ) (hs : s = 1 ∨ s = -1)
    (hd : ∀ i < n, 0 ≤ s * (P.x i - t) ∧ s * (P.x i - t) ≤ 1 / 2) :
    ∀ i < n, P.k i ≠ t → (1 / 2 : ℝ) ≤ P.y i + P.y (i + 1) := by
  intro i hi hn
  have hv := P.vertical i hi
  have ⟨hl, hu⟩ := hd i hi
  have h₀ := P.nonneg i hi.le
  have h₁ := P.nonneg (i + 1) hi
  rcases lt_or_gt_of_ne hn with h | h
  · have hz : ((P.k i : ℤ) : ℝ) + 1 ≤ t := by exact_mod_cast h
    rcases hs with rfl | rfl <;> simp at hl hu <;> linarith
  · have hz : (t : ℝ) + 1 ≤ P.k i := by exact_mod_cast h
    rcases hs with rfl | rfl <;> simp at hl hu <;> linarith

-- The integer/fractional decomposition of each cell gives a signed drift d, bounded
-- between d₀ and 2d₀ except in the two cells immediately adjacent to an integer.
private lemma local_data {w n S p : ℕ} (hw : 0 < w) (P : Track w n S)
    (hc : ∀ i ≤ n, (p : ℝ) ≤ (2 * w : ℝ) * P.x i ∧ (2 * w : ℝ) * P.x i ≤ p + 1) :
    ∃ (s t : ℤ) (d₀ : ℝ), (s = 1 ∨ s = -1) ∧
      (d₀ = 0 ↔ p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1) ∧
      (d₀ ≠ 0 → 1 / (2 * w : ℝ) ≤ d₀) ∧
      ∀ i ≤ n, d₀ ≤ s * (P.x i - t) ∧ s * (P.x i - t) ≤ 1 / 2 ∧
        0 ≤ s * (P.x i - t) ∧ (d₀ ≠ 0 → s * (P.x i - t) ≤ 2 * d₀) := by
  obtain ⟨t, s, q, hs, hq, he, h⟩ := cell_coordinates hw p
  have hd : 0 < (2 * w : ℝ) := by positivity
  refine ⟨s, t, q / (2 * w : ℝ), hs,?_,?_,?_⟩
  · simpa [hd.ne'] using he
  · intro hn; gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun he => hn (by simp [he]))
  intro i hi
  obtain ⟨hl, hu⟩ := h (P.x i) (hc i hi).1 (hc i hi).2
  have hq' : (q : ℝ) + 1 ≤ w := by exact_mod_cast hq
  refine ⟨(div_le_iff₀ hd).2 (by linarith), (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).2 ?_,
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hl) hd, ?_⟩
  · apply le_of_mul_le_mul_left (a := (w : ℝ)) _ (by positivity)
    linarith
  · intro hn
    have hq₁ : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun he => hn (by simp [he]))
    rw [← mul_div_assoc, le_div_iff₀ hd]; linarith

-- Disjoint blocks contain distinct off-center steps; each height can pay for at most two.
private lemma window_count_le (f : ℕ → ℤ) (y : ℕ → ℝ) (t : ℤ) (N w : ℕ)
    (hw : 0 < w) (hy : ∀ i ≤ N, 0 ≤ y i)
    (hwin : ∀ i, i + w ≤ N → ∃ k, i ≤ k ∧ k < i + w ∧ f k ≠ t)
    (hpair : ∀ k < N, f k ≠ t → 1 / 2 ≤ y k + y (k + 1)) :
    (N : ℝ) ≤ (4 * (∑ k ∈ range (N + 1), y k) + 1) * w := by
  classical
  choose! c hc using hwin
  let g (j : ℕ) := c (j * w)
  have hfit (j : ℕ) (hj : j < N / w) : j * w + w ≤ N := by
    simpa [Nat.succ_mul] using (Nat.mul_le_mul_right w hj).trans (Nat.div_mul_le_self N w)
  have lo (j : ℕ) (hj : j < N / w) : j * w ≤ g j := (hc _ (hfit j hj)).1
  have hi (j : ℕ) (hj : j < N / w) : g j < (j + 1) * w := by
    simpa [Nat.succ_mul] using (hc _ (hfit j hj)).2.1
  have hg (j : ℕ) (hj : j < N / w) : g j < N := ((hc _ (hfit j hj)).2.1).trans_le (hfit j hj)
  have inj : Set.InjOn g (range (N / w)) := by
    apply StrictMonoOn.injOn
    intro i hi' j hj hij
    exact (hi i (mem_range.mp hi')).trans_le
      ((Nat.mul_le_mul_right w hij).trans (lo j (mem_range.mp hj)))
  have sub (h : ℕ → ℕ) (hn : ∀ j < N / w, h j ≤ N) (hh : Set.InjOn h (range (N / w))) :
      ∑ j ∈ range (N / w), y (h j) ≤ ∑ i ∈ range (N + 1), y i := by
    rw [← sum_image hh]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi'
      exact mem_range.mpr (by have := hn j (mem_range.mp hj); omega)
    · exact fun i h _ => hy i (Nat.le_of_lt_succ (mem_range.mp h))
  have hsum := sum_le_sum (s := range (N / w)) (fun j hj =>
    hpair (g j) (hg j (mem_range.mp hj)) (hc _ (hfit j (mem_range.mp hj))).2.2)
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at hsum
  have h1 := sub g (fun j h => (hg j h).le) inj
  have h2 := sub (fun j => g j + 1) (fun j h => hg j h)
    (fun _ ha _ hb h => inj ha hb (Nat.succ_injective h))
  have hNr : (N : ℝ) ≤ (((N / w : ℕ) : ℝ) + 1) * w := by
    exact_mod_cast (show N ≤ (N / w + 1) * w by
      rw [Nat.succ_mul, Nat.mul_comm (N / w) w]
      have := Nat.div_add_mod N w
      have := Nat.mod_lt N hw
      omega)
  exact hNr.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg w))

-- Telescoping the signed recurrence over `m` steps.
private lemma mul_sub_eq_intCast_sub_sum_of_succ (Y d : ℕ → ℝ) (K : ℕ → ℤ) (ε : ℤ) (i m : ℕ)
    (hrec : ∀ j < m, (ε : ℝ) * (Y (i + j + 1) - Y (i + j)) = K (i + j) - d (i + j)) :
    (ε : ℝ) * (Y (i + m) - Y i) =
      ((∑ j ∈ range m, K (i + j) : ℤ) : ℝ) - ∑ j ∈ range m, d (i + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hrec m (by omega)
    have h2 := ih (fun j hj => hrec j (by omega))
    rw [show i + (m + 1) = i + m + 1 by omega]
    simp only [sum_range_succ, Int.cast_add]
    linear_combination h1 + h2

-- If `y, y' ≥ 0` and `y' = y + z - S` with `z` an integer and `a ≤ S ≤ 1 - a`,
-- then `a ≤ y + y'`.
private lemma le_add_of_eq_add_intCast_sub {y y' S a : ℝ} (z : ℤ) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hS₁ : a ≤ S) (hS₂ : S ≤ 1 - a) (h : y' = y + z - S) : a ≤ y + y' := by
  by_contra! hlt
  have h0 : (0 : ℝ) < z := by linarith
  have h1 : (z : ℝ) < 1 := by linarith
  have h0' : (0 : ℤ) < z := by exact_mod_cast h0
  have h1' : z < 1 := by exact_mod_cast h1
  omega

-- Signed version: if `y, y' ≥ 0`, `ε = ±1`, `ε * (y' - y) = z - S` with `z` an integer
-- and `a ≤ S ≤ 1 - a`, then `a ≤ y + y'`.
private lemma le_add_of_mul_sub_eq_intCast_sub {y y' S a : ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (z : ℤ) (hy : 0 ≤ y) (hy' : 0 ≤ y') (hS₁ : a ≤ S) (hS₂ : S ≤ 1 - a)
    (h : (ε : ℝ) * (y' - y) = z - S) : a ≤ y + y' := by
  rcases hε with rfl | rfl
  · exact le_add_of_eq_add_intCast_sub z hy hy' hS₁ hS₂ (by push_cast at h; linarith)
  · refine le_add_of_eq_add_intCast_sub (S := 1 - S) (1 - z) hy hy'
      (by linarith) (by linarith) ?_
    push_cast at h ⊢
    linarith

-- General counting bound: if every window of `m` consecutive steps inside `[0, N)`
-- has sum in `[a, 1 - a]`, then `(N + 1 - m) * a ≤ 2 * ∑_{n ≤ N} Y n`.
private lemma natSub_mul_le_two_mul_sum (Y d : ℕ → ℝ) (K : ℕ → ℤ) (ε : ℤ) (N m : ℕ) (a : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hY : ∀ n ≤ N, 0 ≤ Y n)
    (hrec : ∀ n < N, (ε : ℝ) * (Y (n + 1) - Y n) = K n - d n)
    (hwin : ∀ i, i + m ≤ N →
      a ≤ ∑ j ∈ range m, d (i + j) ∧ ∑ j ∈ range m, d (i + j) ≤ 1 - a) :
    ((N + 1 - m : ℕ) : ℝ) * a ≤ 2 * ∑ n ∈ range (N + 1), Y n := by
  have hpair : ∀ i ∈ range (N + 1 - m), a ≤ Y i + Y (m + i) := by
    intro i hi
    rw [mem_range] at hi
    have hiN : i + m ≤ N := by omega
    obtain ⟨h₁, h₂⟩ := hwin i hiN
    have htel := mul_sub_eq_intCast_sub_sum_of_succ Y d K ε i m
      (fun j hj => hrec (i + j) (by omega))
    rw [add_comm m i]
    exact le_add_of_mul_sub_eq_intCast_sub hε _ (hY i (by omega)) (hY (i + m) hiN) h₁ h₂ htel
  have hsum1 : ∑ i ∈ range (N + 1 - m), Y i ≤ ∑ n ∈ range (N + 1), Y n :=
    sum_le_sum_of_subset_of_nonneg
      (fun n hn => by rw [mem_range] at hn ⊢; omega)
      (fun n hn _ => hY n (by rw [mem_range] at hn; omega))
  have hsum2 : ∑ i ∈ range (N + 1 - m), Y (m + i) ≤ ∑ n ∈ range (N + 1), Y n := by
    rw [← sum_Ico_eq_sum_range Y m (N + 1)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun n hn => by rw [mem_Ico] at hn; rw [mem_range]; omega)
      (fun n hn _ => hY n (by rw [mem_range] at hn; omega))
  have hlow : ∑ i ∈ range (N + 1 - m), a ≤ ∑ i ∈ range (N + 1 - m), (Y i + Y (m + i)) :=
    sum_le_sum hpair
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at hlow
  linarith

-- Window bounds: if `m ≥ 1`, `1 / 8 ≤ m * d₀`, `(m - 1) * d₀ < 1 / 8`, and each of the
-- `m` steps lies in `[d₀, 2 * d₀]` and is at most `1 / 2`, then the window sum lies in
-- `[1 / 8, 3 / 4)`.
private lemma window_sum_mem_Ico (d : ℕ → ℝ) (d₀ : ℝ) (i m : ℕ) (hm : 1 ≤ m)
    (hlow : 1 / 8 ≤ (m : ℝ) * d₀) (hup : ((m : ℝ) - 1) * d₀ < 1 / 8)
    (hd : ∀ j < m, d₀ ≤ d (i + j) ∧ d (i + j) ≤ 2 * d₀ ∧ d (i + j) ≤ 1 / 2) :
    1 / 8 ≤ ∑ j ∈ range m, d (i + j) ∧ ∑ j ∈ range m, d (i + j) < 3 / 4 := by
  constructor
  · have h : ∑ j ∈ range m, d₀ ≤ ∑ j ∈ range m, d (i + j) :=
      sum_le_sum fun j hj => (hd j (mem_range.1 hj)).1
    rw [sum_const, card_range, nsmul_eq_mul] at h
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ]
    have h1 : ∑ j ∈ range k, d (i + j) ≤ ∑ j ∈ range k, 2 * d₀ :=
      sum_le_sum fun j hj => (hd j (by rw [mem_range] at hj; omega)).2.1
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    have h2 := (hd k (by omega)).2.2
    push_cast at hup
    linarith

-- Choice of the window length `m = ⌈1 / (8 * d₀)⌉₊`.
private lemma exists_window_length {d₀ w : ℝ} (hw : 0 < w) (hd₀ : 0 < d₀) (hdw : 1 / w ≤ d₀) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / 8 ≤ (m : ℝ) * d₀ ∧ ((m : ℝ) - 1) * d₀ < 1 / 8 ∧
      (m : ℝ) - 1 < w / 8 := by
  have hpos : 0 < 1 / (8 * d₀) := by positivity
  have hmul : 1 / (8 * d₀) * d₀ = 1 / 8 := by field_simp
  have hwd : 1 ≤ w * d₀ := by
    have h := mul_le_mul_of_nonneg_left hdw hw.le
    rwa [mul_one_div_cancel hw.ne'] at h
  have hinv : 1 / (8 * d₀) ≤ w / 8 := by
    by_contra! h
    have := mul_lt_mul_of_pos_right h hd₀
    linarith
  refine ⟨⌈1 / (8 * d₀)⌉₊, ?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_pos.2 hpos
    omega
  · calc (1 : ℝ) / 8 = 1 / (8 * d₀) * d₀ := hmul.symm
      _ ≤ (⌈1 / (8 * d₀)⌉₊ : ℝ) * d₀ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd₀.le
  · have h := Nat.ceil_lt_add_one hpos.le
    calc ((⌈1 / (8 * d₀)⌉₊ : ℝ) - 1) * d₀ < 1 / (8 * d₀) * d₀ :=
          mul_lt_mul_of_pos_right (by linarith) hd₀
      _ = 1 / 8 := hmul
  · have h := Nat.ceil_lt_add_one hpos.le
    linarith

-- Main bound, sharp form: `N ≤ 16 * C * w + w / 8`.
private lemma natCast_le_of_sum_le (Y d : ℕ → ℝ) (K : ℕ → ℤ) (ε : ℤ) (N : ℕ) (d₀ w C : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hw : 0 < w) (hd₀ : 0 < d₀) (hdw : 1 / w ≤ d₀)
    (hY : ∀ n ≤ N, 0 ≤ Y n)
    (hrec : ∀ n < N, (ε : ℝ) * (Y (n + 1) - Y n) = K n - d n)
    (hd : ∀ n < N, d₀ ≤ d n ∧ d n ≤ 2 * d₀ ∧ d n ≤ 1 / 2)
    (hsum : ∑ n ∈ range (N + 1), Y n ≤ C * w) :
    (N : ℝ) ≤ 16 * C * w + w / 8 := by
  obtain ⟨m, hm1, hmlow, hmup, hmw⟩ := exists_window_length hw hd₀ hdw
  have hcount := natSub_mul_le_two_mul_sum Y d K ε N m (1 / 8) hε hY hrec (fun i hi => by
    obtain ⟨h₁, h₂⟩ := window_sum_mem_Ico d d₀ i m hm1 hmlow hmup
      (fun j hj => hd (i + j) (by omega))
    exact ⟨h₁, by linarith⟩)
  have hNat : N ≤ (N + 1 - m) + (m - 1) := by omega
  have hcast := (Nat.cast_le (α := ℝ)).mpr hNat
  rw [Nat.cast_add, Nat.cast_sub hm1, Nat.cast_one] at hcast
  linarith

/-! ### Summing the cell bounds -/

-- Total capacity of all cells: there are only two exceptional residues in each unit interval.
private lemma total_capacity (w A B S : ℕ) :
    ∑ p ∈ range (S * (2 * w)), (if p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1 then B else A) ≤
      S * (2 * w * A + 2 * B) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Nat.succ_mul S, Nat.succ_mul S, sum_range_add]
    refine Nat.add_le_add ih ?_
    have h (r) (hr : r < 2 * w) : (S * (2 * w) + r) % (2 * w) = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    calc _ ≤ ∑ r ∈ range (2 * w),
            (A + (if r = 0 then B else 0) + (if r = 2 * w - 1 then B else 0)) := by
          apply sum_le_sum; intro r hr; rw [h r (mem_range.mp hr)]; split_ifs <;> omega
         _ ≤ _ := by simp [sum_add_distrib]; split_ifs <;> omega

-- Monotonicity makes each nonempty fiber an interval bounded by its first and last indices.
private lemma aggregate_cells {N S w A B : ℕ} (cell : Fin (N + 1) → ℕ) (hmono : Monotone cell)
    (hlt : ∀ i, cell i < S * (2 * w))
    (hcap : ∀ (b l p : ℕ), b + l ≤ N → (∀ i, b ≤ i → i ≤ b + l →
      ∀ hi : i < N + 1, cell ⟨i, hi⟩ = p) →
      l + 1 ≤ if p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1 then B else A) :
    N + 1 ≤ S * (2 * w * A + 2 * B) := by
  calc N + 1 = (univ : Finset (Fin (N + 1))).card := (card_fin _).symm
       _ = ∑ p ∈ range (S * (2 * w)), (univ.filter fun i => cell i = p).card :=
         card_eq_sum_card_fiberwise (fun i _ => mem_range.mpr (hlt i))
       _ ≤ ∑ p ∈ range (S * (2 * w)),
           (if p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1 then B else A) := by
         apply sum_le_sum
         intro p _
         let f := univ.filter fun i => cell i = p
         change f.card ≤ _
         rcases f.eq_empty_or_nonempty with hf | hf
         · simp [hf]
         let a := f.min' hf
         let b := f.max' hf
         have ha : cell a = p := (mem_filter.mp (f.min'_mem hf)).2
         have hb : cell b = p := (mem_filter.mp (f.max'_mem hf)).2
         have hab : a ≤ b := f.min'_le _ (f.max'_mem hf)
         have hsub : f ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨f.min'_le i hi, f.le_max' i hi⟩
         have h₀ : (a : ℕ) ≤ b := hab
         have h := hcap a (b - a : ℕ) p (by have := b.isLt; omega) (fun i hai hib hi => by
           exact le_antisymm
             ((hmono (show (⟨i, hi⟩ : Fin _) ≤ b from (by omega : i ≤ b))).trans hb.le)
             (ha.ge.trans (hmono (show a ≤ (⟨i, hi⟩ : Fin _) from hai))))
         rw [← show (b : ℕ) + 1 - a = (b - a : ℕ) + 1 by omega, ← Fin.card_Icc] at h
         exact (card_le_card hsub).trans h
       _ ≤ _ := total_capacity w A B S

-- Bound one maximal interval in a single cell. Its first vertex is accounted for separately.
private lemma count_cell {w N S : ℕ} (hw : 8 ≤ w) (P : Track w N S) (b l p : ℕ)
    (hb : b + l ≤ N)
    (hc : ∀ i ≤ l, (p : ℝ) ≤ 2 * w * P.x (b + i) ∧ (2 * w : ℝ) * P.x (b + i) ≤ p + 1) :
    l + 1 ≤ if p % (2 * w) = 0 ∨ p % (2 * w) = 2 * w - 1 then 10 * w ^ 2 else 110 * w := by
  cases l with
  | zero => split_ifs <;> nlinarith
  | succ n =>
    let Q := subTrack P (b + 1) n (by omega)
    have hsum : ∑ i ∈ range (n + 1), Q.y i ≤ w := height_budget (by omega) P hb
      (by simpa using (hc 0 (by omega)).1) (hc _ le_rfl).2
    have hcell (i : ℕ) (hi : i ≤ n) : (p : ℝ) ≤ 2 * w * Q.x i ∧ (2 * w : ℝ) * Q.x i ≤ p + 1 := by
      change _ ≤ 2 * w * P.x (b + 1 + i) ∧ (2 * w : ℝ) * P.x (b + 1 + i) ≤ _
      rw [show b + 1 + i = b + (i + 1) by omega]; exact hc (i + 1) (by omega)
    obtain ⟨s, t, δ, hs, hδ, hd, hd'⟩ := local_data (by omega) Q hcell
    split_ifs with he
    · have hcst := away_cost Q t s hs (fun i hi => ⟨(hd' i hi.le).2.2.1, (hd' i hi.le).2.1⟩)
      have h := window_count_le Q.k Q.y t n w (by omega) Q.nonneg
        (fun i hi => Q.changes i (by omega) t) hcst
      have h' : (n : ℝ) ≤ (4 * (w : ℝ) + 1) * w := h.trans (by gcongr)
      have hn : n ≤ (4 * w + 1) * w := by exact_mod_cast h'
      nlinarith
    · have hδ' : δ ≠ 0 := mt hδ.mp he
      have hd₀ := hd hδ'
      have hn := natCast_le_of_sum_le Q.y (fun i => s * (Q.x i - t)) (fun i => s * (Q.k i - t))
        s n δ (2 * w) 1 hs (by positivity) (lt_of_lt_of_le (by positivity) hd₀) hd₀ Q.nonneg
        (fun i hi => by rw [Q.vertical i hi]; push_cast; ring)
        (fun i hi => ⟨(hd' i hi.le).1, (hd' i hi.le).2.2.2 hδ', (hd' i hi.le).2.1⟩)
        (by linarith)
      have hn' : n ≤ 100 * w := by exact_mod_cast (show (n : ℝ) ≤ 100 * w by linarith)
      omega

-- Number the horizontal cells from left to right; the trajectory visits each one at most once.
private lemma track_count {w N S : ℕ} (hw : 8 ≤ w) (P : Track w N S) :
    N + 1 ≤ S * (1000 * w ^ 2) := by
  let cell (i : Fin (N + 1)) := ⌊(2 * w : ℝ) * P.x i⌋₊
  have hwp : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hap : 0 ≤ P.a := by
    by_contra! h
    nlinarith [P.rate, mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg (w : ℝ))]
  have hmono : Monotone cell := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply Nat.floor_mono; gcongr
    have h := P.horizontal i i.isLt
    have hY := P.nonneg (i + 1) i.isLt
    change P.x i ≤ P.x (i + 1)
    linarith [mul_nonneg hap hY]
  have hN := aggregate_cells (S := S) (w := w)
    (A := 110 * w) (B := 10 * w ^ 2) cell hmono (fun i => by
    have hx := P.span (i : ℕ) (Nat.le_of_lt_succ i.isLt)
    apply (Nat.floor_lt (mul_nonneg (by positivity) hx.1)).mpr
    push_cast; nlinarith [mul_lt_mul_of_pos_left hx.2 hwp]) (fun b l p hb hcell => by
    apply count_cell hw P b l p hb
    intro i hi
    have h := hcell (b + i) (by omega) (by omega) (by omega)
    have h₀ := P.span (b + i) (by omega)
    have hs := (Nat.floor_eq_iff (mul_nonneg (by positivity) h₀.1)).mp h
    exact ⟨hs.1, hs.2.le⟩)
  exact hN.trans (Nat.mul_le_mul_left S (by nlinarith))

-- A walk avoiding the set has at most one change of half-plane. One of the two halves of the
-- walk therefore gives a trajectory of at least half the length, up to endpoint rounding.
private lemma upper_bound {w σ : ℕ} (hw : 8 ≤ w)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) (l : ℕ)
    (hl : ((100000 : ℝ) * (σ + 1)) * (w : ℝ) ^ 3 ≤ l) : HitsWalks M l := by
  intro v hv
  by_contra! hav
  have hnat : 100000 * (σ + 1) * w ^ 3 ≤ l := by exact_mod_cast hl
  have hlpos : 0 < l := by
    exact lt_of_lt_of_le (by positivity) hnat
  let n := (l - 1) / 2
  have hn : 2 * n < l := by dsimp [n]; omega
  let mid : Fin l := ⟨n, by omega⟩
  obtain ⟨b, s, hb, hs, hsgn⟩ : ∃ (b : ℕ) (s : ℤ), b + n < l ∧
      (s = 1 ∨ s = -1) ∧ ∀ i : Fin l, b ≤ (i : ℕ) → (i : ℕ) ≤ b + n →
        0 ≤ (s : ℝ) * (mykkeltveitPosition (v i)).im := by
    by_cases hmid : (mykkeltveitPosition (v mid)).im ≤ 0
    · refine ⟨n, -1, by omega, Or.inr rfl, fun i hi _ => ?_⟩
      have h := hM.im_nonpos_of_isDeBruijnWalk (by omega) hv hav (show mid ≤ i from hi) hmid
      simpa using h
    · refine ⟨0, 1, by omega, Or.inl rfl, fun i _ hi => ?_⟩
      have h : mid ≥ i := Fin.mk_le_mk.2 (by simpa [mid] using hi)
      have := mt (hM.im_nonpos_of_isDeBruijnWalk (by omega) hv hav h) hmid
      simpa using (lt_of_not_ge this).le
  let g (i : ℕ) : Fin l := ⟨min (b + i) (l - 1), by omega⟩
  have hg (i) (hi : i ≤ n) : (g i : ℕ) = b + i := min_eq_left (by omega)
  have hg' (i) (hi : i ≤ n) : g i = ⟨b + i, by omega⟩ := Fin.ext (hg i hi)
  have hv' (i : ℕ) (hi : i < n) : IsDeBruijnArc (v (g i)) (v (g (i + 1))) := by
    rw [hg' i hi.le, hg' _ hi]; exact hv (b + i) (by omega)
  obtain ⟨P⟩ := track_of_walk hw (fun i => v (g i)) hv' hM (fun i _ => hav (g i)) s hs
    (fun i hi => hsgn (g i) (by rw [hg i hi]; omega) (by rw [hg i hi]; omega))
  have hp := track_count hw P
  have hln : l ≤ 2 * (n + 1) := by dsimp [n]; omega
  have hw₁ : 1 ≤ w := by omega
  nlinarith only [hnat, hp, hln, Nat.mul_le_mul_right (w ^ 2) hw₁]

/-- **Polynomial remaining path length of Mykkeltveit sets.** For every alphabet size `σ ≥ 2`
there are constants `c₁ > 0` and `c₂ > 0` and a length `W₀` such that, for every `w ≥ W₀` and
every Mykkeltveit set `M` of words `Fin w → Fin σ` (`IsMykkeltveitSet M`), every walk of the de
Bruijn graph of order `w` with `l ≥ c₂ w ^ 3` vertices meets `M` (`HitsWalks M l`), and some walk
with `l ≥ c₁ w ^ 2` vertices avoids `M` (`¬ HitsWalks M l`).

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.3, Theorem 3 (`c₁ w² ≤ g(w) ≤ c₂ w³`), Section 3.4, Lemmas 9–12, and Section
3.5. https://doi.org/10.1089/cmb.2020.0432 -/
public theorem mykkeltveitSet_remainingPath_bounds {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ W₀ : ℕ, ∀ w : ℕ, W₀ ≤ w →
      ∀ M : Set (Fin w → Fin σ), IsMykkeltveitSet M →
        (∀ l : ℕ, c₂ * (w : ℝ) ^ 3 ≤ l → HitsWalks M l) ∧
          ∃ l : ℕ, c₁ * (w : ℝ) ^ 2 ≤ l ∧ ¬ HitsWalks M l := by
  refine ⟨1 / 4096, 100000 * (σ + 1), by norm_num, by positivity, 4096, ?_⟩
  intro w hw M hM
  exact ⟨upper_bound (by omega) hM, lower_bound hw hσ hM⟩

end WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted
