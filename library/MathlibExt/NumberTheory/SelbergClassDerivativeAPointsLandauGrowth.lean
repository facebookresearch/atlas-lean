/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauGamma

/-!
# Growth to the left of the critical strip

For a horizontal displacement `u` bounded by the height, the functional equation loses at most
an exponent proportional to `u`. The constant is independent of the displacement.
-/

open Complex Filter

namespace MetaMathlibExt.SelbergClassFunction

/-- A Selberg class function is bounded on the half-plane `2 ≤ re s`. -/
public lemma exists_norm_le_on_right (F : SelbergClassFunction) :
    ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖F.toFun s‖ ≤ C := by
  refine ⟨∑' n, ‖LSeries.term F.coeff 2 n‖, fun s hs ↦ ?_⟩
  obtain ⟨ha, he⟩ := F.lseries s (by linarith)
  rw [← he]
  exact ha.hasSum.norm_le_of_bounded (F.lseries 2 (by norm_num)).1.norm.hasSum
    (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs))

private lemma gamma_factor (l : ℝ) (hl : 0 < l) (μ : ℂ) (hμ : 0 ≤ μ.re) :
    ∀ᶠ H : ℝ in atTop, ∀ s : ℂ, H ≤ -s.re → -s.re ≤ |s.im| →
      let z := l * s + μ
      let w := l * (1 - (starRingEnd ℂ) s) + μ
      (∀ n : ℕ, z ≠ -n ∧ w ≠ -n) ∧
        ‖Gamma w / Gamma z‖ ≤ |s.im| ^ ((6 * l + 5) * -s.re) := by
  obtain ⟨C, -, hC⟩ := exists_norm_Gamma_ratio_le_rpow
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (5 * l + 2 + ‖μ‖),
    eventually_ge_atTop 1, eventually_gt_atTop ((1 + ‖μ‖) / l)] with H hHC hH hH₁ hHμ
  intro s hu ht z w
  have hu₁ := hH₁.trans hu
  have ht₁ := hu₁.trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hm : 1 + ‖μ‖ < -s.re * l := (div_lt_iff₀ hl).mp (hHμ.trans_le hu)
  have hz : z.im ≠ 0 := by
    intro he
    simp only [z, add_im, im_ofReal_mul] at he
    have he' : |l * s.im| = |μ.im| := by rw [eq_neg_of_add_eq_zero_left he, abs_neg]
    rw [abs_mul, abs_of_pos hl] at he'
    nlinarith [abs_im_le_norm μ, mul_le_mul_of_nonneg_left ht hl.le]
  have hi : w.im = z.im := by simp [w, z]
  constructor
  · intro n
    constructor <;> intro h <;> apply hz
    · simp [h]
    · rw [← hi, h]; simp
  have hw : 1 ≤ w.re := by
    simp only [w, add_re, re_ofReal_mul, sub_re, one_re, conj_re]
    nlinarith [norm_nonneg μ]
  have hd : w.re - z.re = l * (1 - 2 * s.re) := by
    simp only [w, z, add_re, re_ofReal_mul, sub_re, one_re, conj_re]
    ring
  have hzw : z.re ≤ w.re := sub_nonneg.mp (hd ▸ by nlinarith)
  have hd' : w.re - z.re + 2 ≤ (3 * l + 2) * -s.re := by
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_left hu₁ hl.le]
  have hbase : ‖z‖ + (w.re - z.re + 2) ≤ |s.im| ^ (2 : ℝ) := by
    have hs : ‖s‖ ≤ 2 * |s.im| := by
      apply (norm_le_abs_re_add_abs_im s).trans
      rw [abs_of_nonpos (by linarith : s.re ≤ 0)]
      linarith
    have hzn := norm_add_le ((l : ℂ) * s) μ
    rw [norm_mul, Complex.norm_of_nonneg hl.le] at hzn
    change ‖(l : ℂ) * s + μ‖ + _ ≤ _
    rw [Real.rpow_two]
    nlinarith [mul_le_mul_of_nonneg_left hs hl.le,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * l + 2),
      mul_le_mul_of_nonneg_left ht₁ (norm_nonneg μ),
      mul_le_mul_of_nonneg_right (hH.trans (hu.trans ht)) ht₀.le]
  refine (hC z w hi hw hzw).trans ?_
  calc
    _ ≤ |s.im| * (|s.im| ^ (2 : ℝ)) ^ (w.re - z.re + 2) := by
      apply mul_le_mul (hHC.trans (hu.trans ht)) _
        (Real.rpow_nonneg (by linarith [norm_nonneg z]) _) ht₀.le
      exact Real.rpow_le_rpow (by linarith [norm_nonneg z]) hbase (by linarith)
    _ ≤ _ := by
      rw [← Real.rpow_mul ht₀.le]
      conv_lhs => lhs; rw [← Real.rpow_one |s.im|]
      rw [← Real.rpow_add ht₀]
      exact Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith)

/-- In the region `H ≤ -re s ≤ |im s|` a Selberg class function has norm at most
`|im s|^(K * -re s)` for some fixed `H, K ≥ 1`. -/
public theorem exists_norm_le_rpow_on_left (F : SelbergClassFunction) :
    ∃ H K : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ ∀ s : ℂ, H ≤ -s.re → -s.re ≤ |s.im| →
      ‖F.toFun s‖ ≤ |s.im| ^ (K * -s.re) := by
  obtain ⟨C, hC⟩ := F.exists_norm_le_on_right
  let k (j : Fin F.r) := 6 * F.lam j + 5
  have hk : 0 ≤ ∑ j, k j := Finset.sum_nonneg fun j _ ↦ by
    dsimp [k]; linarith [F.lam_pos j]
  have he := eventually_all.mpr fun j ↦ gamma_factor (F.lam j) (F.lam_pos j)
    (F.mu j) (F.mu_re_nonneg j)
  obtain ⟨H, hH, hHC, hHQ, h⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop C).and ((eventually_ge_atTop F.Q).and he))).exists
  refine ⟨H, 4 + ∑ j, k j, hH, by linarith, fun s h₁ h₂ ↦ ?_⟩
  have hu := hH.trans h₁
  have ht := hu.trans h₂
  have ht₀ := zero_lt_one.trans_le ht
  let v := 1 - (starRingEnd ℂ) s
  let z (j : Fin F.r) := (F.lam j : ℂ) * s + F.mu j
  let w (j : Fin F.r) := (F.lam j : ℂ) * v + F.mu j
  have hv : v.re = 1 - s.re := by simp [v]
  have hs₀ : s ≠ 0 := by rintro rfl; simp at ht₀
  have hs₁ : s ≠ 1 := by rintro rfl; simp at ht₀
  have hFE := congrArg norm (F.functionalEquation s hs₀ hs₁ fun j ↦ (h j s h₁ h₂).1)
  simp only [norm_mul, norm_conj, F.norm_omega, one_mul, norm_cpow_eq_rpow_re_of_pos F.Q_pos,
    norm_prod] at hFE
  have hprod : 0 < ∏ j, ‖Gamma (z j)‖ := Finset.prod_pos fun j _ ↦
    norm_pos_iff.mpr (Gamma_ne_zero fun n ↦ ((h j s h₁ h₂).1 n).1)
  have hp : 0 < F.Q ^ s.re := Real.rpow_pos_of_pos F.Q_pos _
  have hratio : ‖F.toFun s‖ = ‖F.toFun v‖ * F.Q ^ (v.re - s.re) *
      ∏ j, ‖Gamma (w j) / Gamma (z j)‖ := by
    simp_rw [norm_div]
    rw [Real.rpow_sub F.Q_pos, Finset.prod_div_distrib, ← mul_div_assoc ‖F.toFun v‖,
      div_mul_div_comm,
      eq_div_iff (mul_pos hp hprod).ne', ← mul_assoc]
    exact hFE
  rw [hratio, add_mul, Real.rpow_add ht₀, Finset.sum_mul, Real.rpow_sum_of_pos ht₀]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have hq : F.Q ^ (v.re - s.re) ≤ |s.im| ^ (3 * -s.re) := by
      exact (Real.rpow_le_rpow F.Q_pos.le (hHQ.trans (h₁.trans h₂)) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
    have hr : ‖F.toFun v‖ ≤ |s.im| ^ (-s.re) := by
      apply ((hC v (by linarith)).trans (hHC.trans (h₁.trans h₂))).trans
      simpa using Real.rpow_le_rpow_of_exponent_le ht hu
    exact (mul_le_mul hr hq (Real.rpow_nonneg F.Q_pos.le _) (by positivity)).trans
      (by rw [← Real.rpow_add ht₀]; apply le_of_eq; congr 1; ring)
  · exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (h j s h₁ h₂).2

end MetaMathlibExt.SelbergClassFunction
