/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KusminLandau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reciprocal phases on a dyadic interval

Assign each integer its forward difference, including the last integer of the block.
For each integer label, count the differences close to it by spacing and estimate the
remaining interval by Kusmin–Landau.
-/

namespace MetaMathlibExt.LogarithmicDivisorMean

open Finset Real
open Complex (I)

noncomputable section

private def wave (y : ℝ) := Complex.exp (2 * (π : ℂ) * I * y)

private lemma trivial_sum (S : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ i ∈ S, wave (f i)‖ ≤ S.card := by
  have h (y : ℝ) : ‖wave y‖ = 1 := by
    unfold wave
    rw [show 2 * (π : ℂ) * I * y = ((2 * π * y : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  exact (norm_sum_le ..).trans (by simp [h])

private lemma cot_cost {s : ℝ} (hs : 0 < s) (hu : s ≤ 0.15) :
    cot (π * (s / 2) / 2) ≤ 1.28 / s := by
  let t := π * (s / 2) / 2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < π / 2 := by unfold t; nlinarith [pi_pos]
  calc
    _ = (tan t)⁻¹ := by rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]
    _ ≤ t⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ht (le_tan ht.le ht')
    _ ≤ _ := by unfold t; field_simp; linarith [pi_gt_d4]

private lemma good_interval {l u : ℕ} (hlu : l ≤ u) {s : ℝ} (hs : 0 < s) (hu : s ≤ 0.15)
    (f d : ℕ → ℝ) (j : ℤ) (hd : ∀ i ∈ Icc l u, f (i + 1) - f i = d i)
    (hm : MonotoneOn d (Set.Icc l u))
    (hg : ∀ i ∈ Icc l u, (j : ℝ) + s / 2 ≤ d i ∧ d i < j + 1 - s / 2) :
    ‖∑ i ∈ Icc l u, wave (f i)‖ ≤ 1.28 / s := by
  let a (k : ℕ) := f (l + k) - (j : ℝ) * k
  have mem (k : ℕ) (hk : k < u - l) : l + k ∈ Icc l u := mem_Icc.mpr (by omega)
  have he (k : ℕ) (hk : k < u - l) : a (k + 1) - a k = d (l + k) - j := by
    unfold a
    rw [← add_assoc, ← hd _ (mem k hk)]
    push_cast
    ring
  have hm' : MonotoneOn (fun k => a (k + 1) - a k) (Set.Iio (u - l)) := by
    intro k hk m hm'' hkm
    change a (k + 1) - a k ≤ a (m + 1) - a m
    rw [he k hk, he m hm'']
    exact sub_le_sub (hm (mem_Icc.mp (mem k hk)) (mem_Icc.mp (mem m hm''))
      (Nat.add_le_add_left hkm l)) le_rfl
  have hg' (k : ℕ) (hk : k < u - l) : a (k + 1) - a k ∈ Set.Icc (s / 2) (1 - s / 2) := by
    rw [he k hk]
    obtain ⟨h₁, h₂⟩ := hg _ (mem k hk)
    constructor <;> linarith
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show u + 1 - l = u - l + 1 by omega]
  refine le_trans (le_of_eq ?_) ((kusmin_landau (by positivity) (by linarith) hm' hg').trans
    (cot_cost hs hu))
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have he' := Complex.exp_int_mul_two_pi_mul_I (-j * (k : ℤ))
  push_cast at he'
  change wave _ = wave (a k)
  unfold wave a
  push_cast
  rw [show 2 * (π : ℂ) * I * ((f (l + k) : ℂ) - j * k) =
    2 * (π : ℂ) * I * f (l + k) + -j * k * (2 * (π : ℂ) * I) by ring,
    Complex.exp_add, he', mul_one]

private lemma fiber_bound {l u : ℕ} {s : ℝ} (hs : 0 < s) (hu : s ≤ 0.15)
    (f d : ℕ → ℝ) (j : ℤ) (hd : ∀ i ∈ Ioc l u, f (i + 1) - f i = d i)
    (hgap : ∀ i ∈ Ioc l u, ∀ k ∈ Ioc l u, i ≤ k →
      ((k : ℝ) - i) * s ^ 2 ≤ d k - d i) :
    ‖∑ i ∈ Ioc l u with ⌊d i + s / 2⌋ = j, wave (f i)‖ ≤ 2.44 / s := by
  let S := (Ioc l u).filter fun i => ⌊d i + s / 2⌋ = j
  let P (i : ℕ) := (j : ℝ) + s / 2 ≤ d i
  let G := S.filter P
  let B := S.filter fun i => ¬ P i
  have mono (i k : ℕ) (hi : i ∈ Ioc l u) (hk : k ∈ Ioc l u) (hik : i ≤ k) : d i ≤ d k := by
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hik))
      (sq_nonneg s)).trans (hgap _ hi _ hk hik))
  have good (i : ℕ) : i ∈ G ↔ i ∈ Ioc l u ∧ (j : ℝ) + s / 2 ≤ d i ∧ d i < j + 1 - s / 2 := by
    simp only [G, S, P, mem_filter, Int.floor_eq_iff]
    constructor
    · rintro ⟨⟨hi, -, hb⟩, ha⟩
      exact ⟨hi, ha, by linarith⟩
    · rintro ⟨hi, ha, hb⟩
      exact ⟨⟨hi, by linarith, by linarith⟩, ha⟩
  have hG : ‖∑ i ∈ G, wave (f i)‖ ≤ 1.28 / s := by
    rcases G.eq_empty_or_nonempty with he | h
    · rw [he, sum_empty, norm_zero]; positivity
    let a := G.min' h
    let b := G.max' h
    obtain ⟨ha, ha', -⟩ := (good a).mp (min'_mem G h)
    obtain ⟨hb, -, hb'⟩ := (good b).mp (max'_mem G h)
    have sub (i : ℕ) (hi : i ∈ Icc a b) : i ∈ Ioc l u :=
      mem_Ioc.mpr ⟨lt_of_lt_of_le (mem_Ioc.mp ha).1 (mem_Icc.mp hi).1,
        (mem_Icc.mp hi).2.trans (mem_Ioc.mp hb).2⟩
    have bounds (i : ℕ) (hi : i ∈ Icc a b) := And.intro
      (ha'.trans (mono a i ha (sub i hi) (mem_Icc.mp hi).1))
      ((mono i b (sub i hi) hb (mem_Icc.mp hi).2).trans_lt hb')
    have he : G = Icc a b := by
      ext i
      exact ⟨fun hi => mem_Icc.mpr ⟨min'_le G i hi, le_max' G i hi⟩,
        fun hi => (good i).mpr ⟨sub i hi, bounds i hi⟩⟩
    rw [he]
    exact good_interval (min'_le_max' G h) hs hu f d j (fun i hi => hd i (sub i hi))
      (fun {i} hi {k} hk hik => mono i k (sub _ (mem_Icc.mpr hi)) (sub _ (mem_Icc.mpr hk)) hik)
      bounds
  have hB : ‖∑ i ∈ B, wave (f i)‖ ≤ 1.15 / s := by
    refine (trivial_sum B f).trans ?_
    rcases B.eq_empty_or_nonempty with he | h
    · rw [he, card_empty, Nat.cast_zero]; positivity
    let a := B.min' h
    let b := B.max' h
    have bad (i : ℕ) (hi : i ∈ B) : i ∈ Ioc l u ∧
        (j : ℝ) ≤ d i + s / 2 ∧ d i < j + s / 2 := by
      obtain ⟨hi, hn⟩ := mem_filter.mp hi
      exact ⟨(mem_filter.mp hi).1, (Int.floor_eq_iff.mp (mem_filter.mp hi).2).1, lt_of_not_ge hn⟩
    obtain ⟨ha, ha', -⟩ := bad a (min'_mem B h)
    obtain ⟨hb, -, hb'⟩ := bad b (max'_mem B h)
    have hab : a ≤ b := min'_le_max' B h
    have h₁ := hgap a ha b hb hab
    have h₂ : (b : ℝ) - a ≤ 1 / s := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mp
      rw [show 1 / s * s ^ 2 = s by field_simp]
      linarith
    have sub : B ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le B i hi, le_max' B i hi⟩
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add_one]
    have : 1 + 1 / s ≤ 1.15 / s := by field_simp; linarith
    linarith
  change ‖∑ i ∈ S, wave (f i)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S P]
  refine (norm_add_le ..).trans ((add_le_add hG hB).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hs.le

private lemma spaced_sum {l u : ℕ} {s A : ℝ} (hs : 0 < s) (hu : s ≤ 0.15) (hA : 0 < A)
    (f d : ℕ → ℝ) (hd : ∀ i ∈ Ioc l u, f (i + 1) - f i = d i)
    (hgap : ∀ i ∈ Ioc l u, ∀ k ∈ Ioc l u, i ≤ k → ((k : ℝ) - i) * s ^ 2 ≤ d k - d i)
    (hr : ∀ i ∈ Ioc l u, -A ≤ d i ∧ d i ≤ -0.24 * A) :
    ‖∑ i ∈ Ioc l u, wave (f i)‖ ≤ (0.76 * A + 2) * (2.44 / s) := by
  let a := -A + s / 2
  let b := -0.24 * A + s / 2
  let J := Icc ⌊a⌋ ⌊b⌋
  have hj : (J.card : ℝ) ≤ 0.76 * A + 2 := by
    have hab := Int.floor_mono (show a ≤ b by unfold a b; linarith)
    have hj' : (J.card : ℤ) = ⌊b⌋ + 1 - ⌊a⌋ := by
      rw [show J = Icc ⌊a⌋ ⌊b⌋ from rfl, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hj'' := congrArg (Int.cast : ℤ → ℝ) hj'
    push_cast at hj''
    have h₁ := Int.floor_le b
    have h₂ := Int.lt_floor_add_one a
    dsimp [a, b] at *
    linarith
  have mem : ∀ i ∈ Ioc l u, ⌊d i + s / 2⌋ ∈ J := by
    intro i hi
    obtain ⟨hl, hu'⟩ := hr i hi
    exact mem_Icc.mpr ⟨Int.floor_mono (by unfold a; linarith),
      Int.floor_mono (by unfold b; linarith)⟩
  rw [← sum_fiberwise_of_maps_to (g := fun i => ⌊d i + s / 2⌋) mem]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul J _ (2.44 / s)
    (fun j _ => fiber_bound hs hu f d j hd hgap)).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

private lemma spacing {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {i k : ℕ} (hi : M < i) (hk : (k : ℝ) ≤ 2 * M) (hik : i ≤ k) :
    ((k : ℝ) - i) * (a / (4 * M ^ 3)) ≤
      -a / (k * ((k : ℝ) + 1)) - -a / (i * ((i : ℝ) + 1)) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    rw [Nat.cast_add_one] at hk ⊢
    have kp : 0 < (k : ℝ) := hM.trans (hi.trans_le (by exact_mod_cast hik))
    have hc : (k : ℝ) * (k + 1) * (k + 1 + 1) ≤ (2 * M) ^ 3 := by
      calc
        _ ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
        _ ≤ _ := by gcongr
    have hs : a / (4 * M ^ 3) ≤ -a / (((k : ℝ) + 1) * (k + 1 + 1)) -
        -a / (k * ((k : ℝ) + 1)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
    linarith [ih (by linarith)]

/-- For real `M ≥ 0`, at most `M + 1` natural numbers lie in `(M, 2M]`. -/
public lemma card_block {M : ℝ} (hM : 0 ≤ M) :
    ((Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) ≤ M + 1 := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : M ≤ 2 * M))]
  linarith [Nat.lt_floor_add_one M, Nat.floor_le (by positivity : 0 ≤ 2 * M)]

/-- For real `a > 0` and `M ≥ 50`, the sum of `exp(2πi a / n)` over integers `M < n ≤ 2M`
has norm at most `3.75 √(a / M) + 10 √(M³ / a)`. -/
public theorem norm_reciprocal_block {a M : ℝ} (ha : 0 < a) (hM : 50 ≤ M) :
    ‖∑ i ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, Complex.exp (2 * (π : ℂ) * I * ((a / i : ℝ) : ℂ))‖ ≤
      3.75 * √(a / M) + 10 * √(M ^ 3 / a) := by
  have mp : 0 < M := by linarith
  let s := √(a / (4 * M ^ 3))
  have hs : 0 < s := by unfold s; positivity
  have hsq : s ^ 2 = a / (4 * M ^ 3) := sq_sqrt (by positivity)
  have h₁ : √(a / M) = 2 * M * s := by
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * M * s)]
    congr 1
    rw [mul_pow, hsq]
    field_simp
    ring
  have h₂ : √(M ^ 3 / a) = 1 / (2 * s) := by
    rw [← sqrt_sq (by positivity : 0 ≤ 1 / (2 * s))]
    congr 1
    rw [div_pow, mul_pow, hsq]
    field_simp
    ring
  rw [h₁, h₂]
  let f (i : ℕ) := a / (i : ℝ)
  let d (i : ℕ) := -a / (i * ((i : ℝ) + 1))
  let S := Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  change ‖∑ i ∈ S, wave (f i)‖ ≤ _
  by_cases hu : s ≤ 0.15
  · have hm (i : ℕ) (hi : i ∈ S) : M < i ∧ (i : ℝ) ≤ 2 * M :=
      ⟨Nat.lt_of_floor_lt (mem_Ioc.mp hi).1,
        (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hi).2⟩
    have hd (i : ℕ) (hi : i ∈ S) : f (i + 1) - f i = d i := by
      have ip := mp.trans (hm i hi).1
      unfold f d
      rw [Nat.cast_add_one]
      field_simp
      ring
    have hr (i : ℕ) (hi : i ∈ S) : -(a / M ^ 2) ≤ d i ∧ d i ≤ -0.24 * (a / M ^ 2) := by
      obtain ⟨hl, hu'⟩ := hm i hi
      have ip := mp.trans hl
      have h₃ : M ^ 2 ≤ (i : ℝ) * (i + 1) := by nlinarith
      have h₄ : 0.24 * ((i : ℝ) * (i + 1)) ≤ M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hM) mp.le]
      unfold d
      constructor
      · rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left ha.le (by positivity) h₃
      · field_simp
        nlinarith [mul_le_mul_of_nonneg_left h₄ ha.le]
    refine (spaced_sum hs hu (by positivity : 0 < a / M ^ 2) f d hd ?_ hr).trans ?_
    · intro i hi k hk hik
      rw [hsq]
      exact spacing ha mp (hm i hi).1 (hm k hk).2 hik
    · have he : a / M ^ 2 = 4 * M * s ^ 2 := by rw [hsq]; field_simp
      rw [he]
      field_simp
      nlinarith [mul_pos mp (sq_pos_of_pos hs)]
  · refine (trivial_sum S f).trans ((card_block mp.le).trans ?_)
    have h : 0 < 1 / (2 * s) := by positivity
    nlinarith

end

end MetaMathlibExt.LogarithmicDivisorMean
