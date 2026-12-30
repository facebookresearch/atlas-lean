/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Smooth integer cutoffs

Translate a step or a short interval by the sum of finitely many uniform box indices.
The differences of the smoothed steps telescope, with no limiting Fourier expansion.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Convolution with `r` normalized boxes of length `n` on the integers. -/
def smooth (n : ℕ) (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => f
  | r + 1 => fun d => (n : ℝ)⁻¹ * ∑ i ∈ range n, smooth n f r (d - i)

/-- Smoothed left half-line. -/
def cutoff (l : ℕ) : ℤ → ℝ :=
  smooth (width l / 512) (fun d => if 2 * d ≤ width l then 1 else 0) 32

/-- One band in the partition of positive differences. -/
def band (l : ℕ) (d : ℤ) : ℝ := cutoff l d - cutoff (l - 1) d

/-- Smooth frequency mask in the lower half of a frequency interval. -/
def mask (l : ℕ) : ℤ → ℝ :=
  smooth (width l / 1024) (fun d => if 18 * (width l : ℤ) ≤ 64 * d ∧
    64 * d < 19 * (width l : ℤ) then 1 else 0) 12

/-- Mean square of the mask, used to normalize the shift average. -/
def maskMass (l : ℕ) : ℝ := len l * ∑ k ∈ range (width l), mask l k ^ 2

/-- Fourier coefficient of a band, extended by zero outside centered representatives. -/
def multiplier (l : ℕ) (ν : ℤ) : ℂ :=
  if (ν : ZMod (width l)).valMinAbs = ν then
    (width l : ℂ)⁻¹ * ZMod.dft (fun z : ZMod (width l) => (band l z.val : ℂ)) ν
  else 0

/-- For `n > 0`, smoothing preserves the value `c` at `d` if `f = c` on the whole
integer interval from `d - r * (n - 1)` to `d`. -/
theorem smooth_const {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ) (r : ℕ) (d : ℤ) (c : ℝ)
    (h : ∀ k : ℤ, d - r * ((n : ℤ) - 1) ≤ k → k ≤ d → f k = c) : smooth n f r d = c := by
  induction r generalizing d with
  | zero => exact h d (by simp) le_rfl
  | succ r ih =>
    simp only [smooth]
    rw [sum_congr (s₂ := range n) rfl (g := fun _ => c) (fun i hi => ih (d - i) (by
      intro k hk hk'
      have hi' := mem_range.mp hi
      apply h k _ (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      omega)), sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

private theorem width_ge {l : ℕ} (hl : 11 ≤ l) : 2048 ≤ width l :=
  Nat.pow_le_pow_right (n := 2) (by decide) hl

private theorem cutoff_one {l : ℕ} (hl : 11 ≤ l) {d : ℤ} (hd : 2 * d ≤ width l) :
    cutoff l d = 1 := by
  have := width_ge hl
  exact smooth_const (by omega : 0 < width l / 512) _ _ _ _ fun k _ hk => ite_eq_left (by omega)

/-- At levels `l ≥ 11` the cutoff vanishes for `8d ≥ 5 * 2 ^ l`. -/
theorem cutoff_zero {l : ℕ} (hl : 11 ≤ l) {d : ℤ} (hd : 5 * (width l : ℤ) ≤ 8 * d) :
    cutoff l d = 0 := by
  have := width_ge hl
  apply smooth_const (by omega : 0 < width l / 512)
  intro k hk _
  norm_num only [Nat.cast_ofNat] at hk
  exact ite_eq_right (by omega)

/-- At levels `l ≥ 11` the cutoff takes values in `[0,1]`. -/
theorem cutoff_mem {l : ℕ} (hl : 11 ≤ l) (d : ℤ) : cutoff l d ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := width_ge hl
  have hn : 0 < (↑(width l / 512) : ℝ) := by exact_mod_cast (show 0 < width l / 512 by omega)
  unfold cutoff
  generalize 32 = r
  induction r generalizing d with
  | zero => simp only [smooth]; split <;> simp
  | succ r ih =>
    rw [smooth]
    refine ⟨mul_nonneg (inv_nonneg.mpr hn.le) (sum_nonneg fun i _ => (ih _).1), ?_⟩
    rw [inv_mul_le_iff₀ hn, mul_one]
    exact (sum_le_sum (s := range (width l / 512)) (fun i _ => (ih (d - i)).2)).trans (by simp)

/-- For `l ≥ 12` a nonzero band value requires `1/4 < d / 2^l < 5/8`. -/
theorem band_support {l : ℕ} (hl : 12 ≤ l) {d : ℤ} (hd : band l d ≠ 0) :
    (width l : ℤ) < 4 * d ∧ 8 * d < 5 * (width l : ℤ) := by
  have hw : width l = width (l - 1) * 2 := by
    simpa only [width, pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)] using
      (pow_succ (2 : ℕ) (l - 1))
  contrapose! hd
  unfold band
  by_cases h : (width l : ℤ) < 4 * d
  · specialize hd h
    rw [cutoff_zero (by omega) hd, cutoff_zero (by omega) (by omega), sub_self]
  · rw [cutoff_one (by omega) (by omega), cutoff_one (by omega) (by omega), sub_self]

/-- For `D ≥ 12` and `2d ≤ 2^D`, the bands from `12` through `D` sum to `1 - cutoff 11 d`. -/
theorem sum_band {D : ℕ} (hD : 12 ≤ D) {d : ℤ} (hd : 2 * d ≤ width D) :
    ∑ l ∈ Icc 12 D, band l d = 1 - cutoff 11 d := by
  have hs : Icc 12 D = Ico 12 (D + 1) := by ext i; simp
  rw [hs]
  let f : ℕ → ℝ := fun l => cutoff (l - 1) d
  convert sum_Ico_sub f (by omega : 12 ≤ D + 1) using 1
  · simp [band, f]
  · simp [f, cutoff_one (by omega : 11 ≤ D) hd]

/-- For `l ≥ 12` a nonzero mask value requires `9/32 ≤ k / 2^l < 10/32`. -/
theorem mask_support {l : ℕ} (hl : 12 ≤ l) {k : ℤ} (hk : mask l k ≠ 0) :
    9 * (width l : ℤ) ≤ 32 * k ∧ 32 * k < 10 * (width l : ℤ) := by
  have := width_ge (by omega : 11 ≤ l)
  contrapose! hk
  apply smooth_const (by omega : 0 < width l / 1024)
  intro i hi hi'
  norm_num only [Nat.cast_ofNat] at hi
  exact ite_eq_right (by omega)

/-- For `l ≥ 12` the mask has mean square at least `1/256`. -/
theorem maskMass_ge {l : ℕ} (hl : 12 ≤ l) : 1 / 256 ≤ maskMass l := by
  have hw := width_ge (by omega : 11 ≤ l)
  have hd : 256 ∣ width l := Nat.pow_dvd_pow 2 (by omega : 8 ≤ l)
  have he := Nat.div_mul_cancel hd
  let s := Ico (75 * (width l / 256)) (76 * (width l / 256))
  have hs : s ⊆ range (width l) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]; omega
  have hp : ∀ k ∈ s, mask l k = 1 := by
    intro k hk
    rw [mem_Ico] at hk
    apply smooth_const (by omega : 0 < width l / 1024)
    intro i hi hi'
    norm_num only [Nat.cast_ofNat] at hi
    exact ite_eq_left (by constructor <;> omega)
  rw [maskMass, len, le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun k : ℕ => mask l k ^ 2)
    (fun _ _ _ => sq_nonneg _))
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => by rw [hp i hi, one_pow]),
    sum_const, nsmul_eq_mul, mul_one, show s.card = width l / 256 by
      unfold s; rw [Nat.card_Ico]; omega]
  have he' : (↑(width l / 256) : ℝ) * 256 = width l := by exact_mod_cast he
  linarith

/-- For `l ≤ D` and `0 ≤ d < 2^l`, `ZMod.invDFT_apply` recovers the band from its
coefficients padded to the integer interval `[-2^D,2^D]`. -/
theorem band_eq_sum {D l : ℕ} (hl : l ≤ D) {d : ℤ} (hd : 0 ≤ d) (hd' : d < width l) :
    (band l d : ℂ) = ∑ ν ∈ Icc (-(width D : ℤ)) (width D : ℤ),
      multiplier l ν * phase l (ν * d) := by
  let f := fun z : ZMod (width l) => (band l z.val : ℂ)
  have he : (d : ZMod (width l)).val = d.toNat := by
    rw [← ZMod.val_natCast_of_lt (by omega : d.toNat < width l),
      ← Int.cast_natCast, Int.toNat_of_nonneg hd]
  have ht := congrFun (ZMod.dft.symm_apply_apply f) (d : ZMod (width l))
  rw [show f (d : ZMod (width l)) = (band l d : ℂ) by
    unfold f; rw [he, Int.toNat_of_nonneg hd], ZMod.invDFT_apply, smul_eq_mul, mul_sum] at ht
  rw [← ht]
  refine sum_of_injOn ZMod.valMinAbs (fun _ _ _ _ h => ZMod.valMinAbs_inj.mp h) ?_ ?_ ?_
  · intro z _
    have := ZMod.natAbs_valMinAbs_le z
    have : width l ≤ width D := Nat.pow_le_pow_right (by decide) hl
    exact mem_Icc.mpr (by omega)
  · intro ν _ hν
    have hn : (ν : ZMod (width l)).valMinAbs ≠ ν := fun h =>
      hν ⟨ν, mem_univ _, h⟩
    rw [multiplier, ite_eq_right hn, zero_mul]
  · intro z _
    simp only [multiplier, phase, ZMod.coe_valMinAbs, ite_true, Int.cast_mul, f, smul_eq_mul]
    ring

private def box (n : ℕ) (χ : ℤ → ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i ∈ range n, χ i

private theorem box_le {n : ℕ} (hn : 0 < n) {χ : ℤ → ℂ}
    (ha : ∀ i j, χ (i + j) = χ i * χ j) (hu : ∀ i, ‖χ i‖ = 1)
    {u : ℝ} (h : u ≤ 1024 * n * ‖1 - χ 1‖) : ‖box n χ‖ * (1 + u) ≤ 2049 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hb : ‖box n χ‖ ≤ 1 := by
    rw [box, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn', mul_one]
    exact (norm_sum_le _ _).trans (by simp [hu])
  have he : (∑ i ∈ range n, χ i) * (1 - χ 1) = χ 0 - χ n := by
    rw [sum_mul]
    simpa only [mul_sub, mul_one, ← ha, Nat.cast_succ, Nat.cast_zero] using
      sum_range_sub' (fun i : ℕ => χ i) n
  have hc : ‖box n χ‖ * n * ‖1 - χ 1‖ ≤ 2 := by
    rw [box, norm_mul, norm_inv, Complex.norm_natCast, mul_right_comm (n : ℝ)⁻¹ _ (n : ℝ),
      inv_mul_cancel₀ hn'.ne', one_mul, ← norm_mul, he]
    exact (norm_sub_le _ _).trans (by simp [hu]; norm_num)
  rw [mul_add, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (box n χ))]

private theorem smooth_sum {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ) (r : ℕ) (a b : ℤ)
    (hf : ∀ k, f k ≠ 0 → a ≤ k ∧ k + r * ((n : ℤ) - 1) < b)
    {χ : ℤ → ℂ} (ha : ∀ i j, χ (i + j) = χ i * χ j) :
    ∑ k ∈ Ico a b, (smooth n f r k : ℂ) * χ k =
      box n χ ^ r * ∑ k ∈ Ico a b, (f k : ℂ) * χ k := by
  induction r with
  | zero => simp [smooth]
  | succ r ih =>
    simp only [Nat.cast_succ, add_mul, one_mul] at hf
    have hsup (k : ℤ) (hk : smooth n f r k ≠ 0) : a ≤ k ∧ k + (n - 1 : ℤ) < b := by
      by_contra hc
      apply hk
      apply smooth_const hn
      intro d hd hd'
      by_contra hne
      have := hf d hne
      omega
    rw [pow_succ', mul_assoc, ← ih (fun k hk => by have := hf k hk; omega)]
    simp only [smooth, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, mul_assoc, sum_mul, ← mul_sum]
    unfold box
    rw [mul_assoc, sum_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    let s := (Ico a b).filter fun k => smooth n f r k ≠ 0
    have hs : (∑ k ∈ Ico a b, (smooth n f r k : ℂ) * χ k) =
        ∑ k ∈ s, (smooth n f r k : ℂ) * χ k := by
      symm
      refine sum_subset (filter_subset _ _) fun k hk hk' => ?_
      have hz : smooth n f r k = 0 := by by_contra hne; exact hk' (mem_filter.mpr ⟨hk, hne⟩)
      simp [hz]
    rw [hs, mul_sum]
    symm
    refine sum_of_injOn (fun k => k + (i : ℤ)) (add_left_injective _).injOn ?_ ?_ ?_
    · intro k hk
      have := hsup k (mem_filter.mp hk).2
      exact mem_Ico.mpr (by dsimp; omega)
    · intro k hk hnmem
      have hz : smooth n f r (k - i) = 0 := by
        by_contra hne
        have := hsup (k - i) hne
        exact hnmem ⟨k - i, mem_filter.mpr ⟨mem_Ico.mpr (by omega), hne⟩, sub_add_cancel _ _⟩
      simp [hz]
    · intro k _
      rw [add_sub_cancel_right, ha]; ring

private theorem phase_exp (l : ℕ) (k : ℤ) :
    phase l k = Complex.exp (Complex.I * ↑(2 * Real.pi * k / (width l : ℝ))) := by
  rw [phase, ZMod.stdAddChar_coe]
  push_cast
  congr 1; ring

/-- The phase increment is at most `2π |i - j| / 2^l` by
`Real.norm_exp_I_mul_ofReal_sub_one_le`. -/
theorem phase_sub_le (l : ℕ) (i j : ℤ) :
    ‖phase l i - phase l j‖ ≤ 2 * Real.pi * |((i - j : ℤ) : ℝ)| / width l := by
  rw [show phase l i - phase l j = (phase l (i - j) - 1) * phase l j by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul], norm_mul, norm_phase, mul_one, phase_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (by positivity : 0 < (width l : ℝ))]

/-- The chord of a root of unity controls the centered representative. -/
private theorem chord_ge (l : ℕ) (k : ℤ) (hk : k.natAbs ≤ width l / 2) :
    4 * |(k : ℝ)| / width l ≤ ‖1 - phase l k‖ := by
  have hw : 0 < (width l : ℝ) := by unfold width; positivity
  have ht : |(k : ℝ)| * 2 ≤ width l := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (show k.natAbs * 2 ≤ width l by omega)
  rw [norm_sub_rev, phase_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : |2 * Real.pi * k / (width l : ℝ) / 2| = Real.pi * |(k : ℝ)| / width l := by
    rw [abs_div, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hs := Real.mul_abs_le_abs_sin (show |2 * Real.pi * k / (width l : ℝ) / 2| ≤ Real.pi / 2 by
    rw [he]; field_simp; nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le])
  rw [he] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))
  field_simp
  linarith

/-- Suppose `|f| ≤ 1` and `[a,b)` contains `[k,k + r(n-1)]` for each `k` in its support.
For `n > 0` and `2^l ≤ 1024n`, smoothing by `r` boxes bounds the Fourier sum by
`2049^r` times the interval cardinality times `weight l x 0 ^ r`. -/
theorem smooth_sum_le {D l n : ℕ} (hn : 0 < n) (hn' : width l ≤ 1024 * n)
    (f : ℤ → ℝ) (r : ℕ) (a b : ℤ) (hf' : ∀ k, ‖f k‖ ≤ 1)
    (hf : ∀ k, f k ≠ 0 → a ≤ k ∧ k + r * ((n : ℤ) - 1) < b) (x : Point D) :
    ‖∑ k ∈ Ico a b, (smooth n f r k : ℂ) * wave k x‖ ≤
      2049 ^ r * (Ico a b).card * weight l x 0 ^ r := by
  have ha (i j : ℤ) : wave (i + j) x = wave i x * wave j x := by
    simp only [wave, Int.cast_add, add_mul, AddChar.map_add_eq_mul]
  have hu (i : ℤ) := norm_wave i x
  have hw : gap x 0 ≤ ‖1 - wave 1 x‖ := by
    have hc := chord_ge _ _ (ZMod.natAbs_valMinAbs_le x)
    rw [phase, ZMod.coe_valMinAbs] at hc
    rw [wave, Int.cast_one, one_mul, gap, sub_zero, len]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_eq_mul_inv] at hc
    nlinarith [show 0 ≤ (x.valMinAbs.natAbs : ℝ) * (width (D + 6) : ℝ)⁻¹ by positivity]
  have hb := box_le hn (χ := fun i => wave i x) ha hu (mul_le_mul
    (show (width l : ℝ) ≤ 1024 * n by exact_mod_cast hn') hw (by unfold gap len; positivity)
      (by positivity))
  have hpos : 0 < 1 + width l * gap x 0 := by unfold gap len; positivity
  rw [smooth_sum hn f r a b hf (χ := fun i => wave i x) ha, norm_mul, norm_pow]
  rw [mul_right_comm (2049 ^ r : ℝ), weight, ← mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ?_ _) ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) (by positivity)
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos]; exact hb
  · simpa using sum_le_card_nsmul (Ico a b) (fun k => ‖(f k : ℂ) * wave k x‖) 1
      (fun k _ => by simpa using hf' k)

private theorem sum_nat_int (n : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ range n, f k = ∑ k ∈ Ico (0 : ℤ) n, f k := by
  refine sum_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_ (by intros; rfl)
  · intro k hk; simpa using hk
  · intro k _ j _ he; exact_mod_cast he
  · intro k hk
    rw [mem_Ico] at hk
    exact ⟨k.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hk.1⟩

private theorem smooth_diff (n : ℕ) (f : ℤ → ℝ) (r : ℕ) (d : ℤ) :
    smooth n f r d - smooth n f r (d - 1) = smooth n (fun k => f k - f (k - 1)) r d := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih =>
    simp only [smooth, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sub_right_comm d 1, ih]

private theorem cutoff_diff_le {l i : ℕ} (hi : 11 ≤ i) (hl : i ≤ l) (hl' : l ≤ i + 1)
    {χ : ℤ → ℂ} (ha : ∀ j k, χ (j + k) = χ j * χ k) (hu : ∀ j, ‖χ j‖ = 1)
    {u : ℝ} (hu' : 0 ≤ u) (hc : 4 * u ≤ width l * ‖1 - χ 1‖) :
    ‖∑ k ∈ Ico (0 : ℤ) (width l), ((cutoff i k - cutoff i (k - 1) : ℝ) : ℂ) * χ k‖ *
      (1 + u) ^ 32 ≤ 2049 ^ 32 := by
  let f := fun d : ℤ => if 2 * d ≤ width i then (1 : ℝ) else 0
  let g := fun k : ℤ => f k - f (k - 1)
  let n := width i / 512
  have hw := width_ge hi
  have hn : 0 < n := by unfold n; omega
  have hs : width i ≤ width l := Nat.pow_le_pow_right (by decide) hl
  have hlw : width l ≤ width i * 2 := Nat.pow_le_pow_right (n := 2) (by decide) hl'
  have hdiv := Nat.div_mul_cancel (show 512 ∣ width i from Nat.pow_dvd_pow 2 (by omega : 9 ≤ i))
  have hu₁ : u ≤ 1024 * n * ‖1 - χ 1‖ := by
    have hle : (width l : ℝ) ≤ 1024 * n := by
      exact_mod_cast (show width l ≤ 1024 * n by unfold n; omega)
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (1 - χ 1))]
  have he (k : ℤ) : g k = if k = (width i : ℤ) / 2 + 1 then -1 else 0 := by
    unfold g f
    split_ifs <;> first | ring1 | omega
  have hg (k : ℤ) (hk : g k ≠ 0) : 0 ≤ k ∧ k + (↑(32 : ℕ) : ℤ) * ((n : ℤ) - 1) < width l := by
    rw [he] at hk
    have hk' : k = (width i : ℤ) / 2 + 1 := by
      by_contra hh; rw [ite_eq_right hh] at hk; contradiction
    unfold n; norm_num only [Nat.cast_ofNat]; omega
  have hg' : ‖∑ k ∈ Ico (0 : ℤ) (width l), (g k : ℂ) * χ k‖ ≤ 1 := by
    have hmem : (width i : ℤ) / 2 + 1 ∈ Ico (0 : ℤ) (width l) := mem_Ico.mpr (by omega)
    rw [sum_eq_single_of_mem _ hmem]
    · simp [he, hu]
    · intro k _ hne; rw [he, ite_eq_right hne, Complex.ofReal_zero, zero_mul]
  simp_rw [cutoff, smooth_diff]
  rw [smooth_sum hn g 32 0 (width l) hg ha, norm_mul, norm_pow, mul_right_comm, ← mul_pow]
  exact (mul_le_of_le_one_right (by positivity) hg').trans
    (pow_le_pow_left₀ (by positivity) (box_le hn ha hu hu₁) 32)

private theorem band_diff {l : ℕ} (hl : 12 ≤ l) {χ : ℤ → ℂ}
    (ha : ∀ j k, χ (j + k) = χ j * χ k) :
    (1 - χ 1) * (∑ k ∈ Ico (0 : ℤ) (width l), (band l k : ℂ) * χ k) =
      ∑ k ∈ Ico (0 : ℤ) (width l), ((band l k - band l (k - 1) : ℝ) : ℂ) * χ k := by
  have h0 : band l (-1) = 0 := by by_contra hn; have := band_support hl hn; omega
  have h1 : band l ((width l : ℤ) - 1) = 0 := by
    by_contra hn; have := band_support hl hn; have := width_ge (by omega : 11 ≤ l); omega
  let F := fun i : ℕ => (band l ((i : ℤ) - 1) : ℂ) * χ i
  have he : ∑ i ∈ range (width l), (F (i + 1) - F i) = 0 := by
    rw [sum_range_sub]
    simp only [F, h1, Nat.cast_zero, zero_sub, h0, Complex.ofReal_zero, zero_mul, sub_self]
  rw [← sum_nat_int (width l) (fun k => (band l k : ℂ) * χ k),
    ← sum_nat_int (width l) (fun k => ((band l k - band l (k - 1) : ℝ) : ℂ) * χ k)]
  apply sub_eq_zero.mp
  rw [mul_sum, ← sum_sub_distrib, ← neg_eq_zero, ← sum_neg_distrib, ← he]
  refine sum_congr rfl fun i _ => ?_
  simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Complex.ofReal_sub, ha]
  ring

private theorem dft_band (l : ℕ) (ν : ℤ) :
    ZMod.dft (fun z : ZMod (width l) => (band l z.val : ℂ)) ν =
      ∑ k ∈ Ico (0 : ℤ) (width l), (band l k : ℂ) * phase l (-(k * ν)) := by
  rw [ZMod.dft_apply, ← sum_nat_int _ (fun k => (band l k : ℂ) * phase l (-(k * ν)))]
  symm
  refine sum_bij (fun k _ => (k : ZMod (width l))) (by simp) ?_ ?_ ?_
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val he
  · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val _⟩
  · intro i hi
    simp only [ZMod.val_natCast_of_lt (mem_range.mp hi), smul_eq_mul, phase, Int.cast_neg,
      Int.cast_mul, Int.cast_natCast, mul_comm]

/-- Uniformly for `l ≥ 12`, the band coefficients decay as `(1 + |ν|)⁻³³`. -/
theorem multiplier_le : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 12 ≤ l → ∀ ν : ℤ,
    ‖multiplier l ν‖ * (1 + |(ν : ℝ)|) ^ 33 ≤ C := by
  refine ⟨2 * 2049 ^ 32, by positivity, ?_⟩
  intro l hl ν
  rw [multiplier]
  split_ifs with hν
  · let χ := fun k : ℤ => phase l (-(k * ν))
    let S := ∑ k ∈ Ico (0 : ℤ) (width l), (band l k : ℂ) * χ k
    have ha (j k : ℤ) : χ (j + k) = χ j * χ k := by unfold χ; rw [add_mul, neg_add, phase_add]
    have hu (j : ℤ) : ‖χ j‖ = 1 := norm_phase _ _
    have hw : 0 < (width l : ℝ) := by unfold width; positivity
    rw [dft_band, norm_mul, norm_inv, Complex.norm_natCast]
    change (width l : ℝ)⁻¹ * ‖S‖ * _ ≤ _
    by_cases hz : ν = 0
    · rw [hz, Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
      have hs : ‖S‖ ≤ width l := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
        · intro k _
          rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, band]
          have h₁ := cutoff_mem (by omega : 11 ≤ l) k
          have h₂ := cutoff_mem (by omega : 11 ≤ l - 1) k
          exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
        · rw [nsmul_eq_mul, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast]
      exact (show (width l : ℝ)⁻¹ * ‖S‖ ≤ 1 by rw [inv_mul_le_iff₀ hw, mul_one]; exact hs).trans
        (by norm_num)
    have hu' := abs_nonneg (ν : ℝ)
    have hc : 4 * |(ν : ℝ)| ≤ width l * ‖1 - χ 1‖ := by
      have hn := ZMod.natAbs_valMinAbs_le (ν : ZMod (width l))
      rw [hν] at hn
      have he := chord_ge l (-ν) (by rw [Int.natAbs_neg]; exact hn)
      rw [Int.cast_neg, abs_neg, div_le_iff₀ hw, mul_comm _ (width l : ℝ)] at he
      simpa only [χ, one_mul] using he
    have h₁ := cutoff_diff_le (by omega : 11 ≤ l) le_rfl (Nat.le_succ _) ha hu hu' hc
    have h₂ := cutoff_diff_le (by omega : 11 ≤ l - 1) (Nat.sub_le _ _) (by omega) ha hu hu' hc
    have he : ‖1 - χ 1‖ * ‖S‖ * (1 + |(ν : ℝ)|) ^ 32 ≤ 2 * 2049 ^ 32 := by
      rw [← norm_mul, band_diff hl ha]
      simp only [band, sub_sub_sub_comm (cutoff l _) (cutoff (l - 1) _)
        (cutoff l _) (cutoff (l - 1) _), Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib] at h₁ h₂
      apply le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity))
      rw [add_mul]; exact (add_le_add h₁ h₂).trans_eq (by ring)
    have hn : 1 ≤ |(ν : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast (show 1 ≤ ν.natAbs by omega)
    rw [mul_assoc, inv_mul_le_iff₀ hw, pow_succ, ← mul_assoc]
    have hh : 1 + |(ν : ℝ)| ≤ width l * ‖1 - χ 1‖ := by linarith
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    exact (le_of_eq (by ring : _ = (width l : ℝ) * (‖1 - χ 1‖ * ‖S‖ *
      (1 + |(ν : ℝ)|) ^ 32))).trans (mul_le_mul_of_nonneg_left he hw.le)
  · rw [norm_zero, zero_mul]; positivity

/-- At `l ≥ 12` the Fourier sum of the mask is bounded by a constant times
`2^l * weight l x 0 ^ 12`, uniformly in the grid depth. -/
theorem mask_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ {D l : ℕ}, 12 ≤ l → ∀ x : Point D,
    ‖∑ k ∈ range (width l), (mask l k : ℂ) * wave k x‖ ≤
      C * width l * weight l x 0 ^ 12 := by
  refine ⟨2049 ^ 12, by positivity, ?_⟩
  intro D l hl x
  have hw := width_ge (by omega : 11 ≤ l)
  have he := Nat.div_mul_cancel (show 1024 ∣ width l from Nat.pow_dvd_pow 2 (by omega : 10 ≤ l))
  rw [sum_nat_int (width l) (fun k => (mask l k : ℂ) * wave k x)]
  have hc : (Ico (0 : ℤ) (width l)).card = width l := by
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  conv_rhs => arg 1; arg 2; rw [← hc]
  apply smooth_sum_le (by omega : 0 < width l / 1024) (by omega)
  · intro k; split <;> simp
  · intro k hk
    split at hk
    · norm_num only [Nat.cast_ofNat]; omega
    · exact (hk rfl).elim

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
