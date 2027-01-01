/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import MathlibExt.Probability.LearningTheory.Rademacher

/-!
# Rounding the coefficients of a polynomial to modulus one

`exists_unimodular_rounding`: if the coefficients `c k`, `k ≤ n`, have modulus at most `1` and
`∑ k, (1 - ‖c k‖ ^ 2) ≤ V`, some coefficients of modulus `1` change the values of the polynomial on
the unit circle by at most `2 * √(2 * log (4 * (n + 1) ^ 2)) * √V + 7`. The statement and its
constants are derived here.
-/

public section

namespace MathlibExt.Analysis.UltraflatPolynomials

open Complex Finset
open scoped Real

/-- Signs that balance finitely many real vectors, from Massart's finite-class lemma. -/
private theorem exists_signs_sum_le {m : ℕ} {S : Finset (Fin m → ℝ)} (hS : S.Nonempty) {V : ℝ}
    (hV : ∀ v ∈ S, ∑ k, v k ^ 2 ≤ V) :
    ∃ s : Fin m → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ v ∈ S, ∑ k, s k * v k ≤ √(2 * Real.log S.card) * √V := by
  have hsup : S.sup' hS (fun v => √(∑ i, v i ^ 2)) ≤ √V :=
    Finset.sup'_le _ _ fun v hv => Real.sqrt_le_sqrt (hV v hv)
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hmass : (∑ σ : Fin m → Bool,
      S.sup' hS (fun v => ∑ i, (if σ i then (1 : ℝ) else -1) * v i)) ≤
      ∑ _σ : Fin m → Bool, √(2 * Real.log S.card) * √V := by
    refine ((div_le_iff₀ hpos).1 (massart_finite_class hS)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ m : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)) hpos.le
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le univ_nonempty hmass
  refine ⟨fun k => if σ k then 1 else -1, fun k => ?_, fun v hv => ?_⟩
  · by_cases h : σ k <;> simp [h]
  · exact (Finset.le_sup' (fun v : Fin m → ℝ => ∑ k, (if σ k then (1 : ℝ) else -1) * v k)
      hv).trans hσ

/-- Signs that balance finitely many complex vectors. -/
private theorem exists_signs_norm_sum_le {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → Fin m → ℂ) {V : ℝ} (hV : ∀ i, ∑ k, ‖w i k‖ ^ 2 ≤ V) :
    ∃ s : Fin m → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ i, ‖∑ k, (s k : ℂ) * w i k‖ ≤ 2 * √(2 * Real.log (4 * Fintype.card ι)) * √V := by
  classical
  -- balance the real and imaginary parts and their opposites
  let u : ι × Fin 4 → Fin m → ℝ := fun p k =>
    ![(w p.1 k).re, -(w p.1 k).re, (w p.1 k).im, -(w p.1 k).im] p.2
  obtain ⟨S, hSu⟩ : ∃ S : Finset (Fin m → ℝ), S = univ.image u := ⟨_, rfl⟩
  have hS : S.Nonempty := hSu ▸ univ_nonempty.image _
  have hcard : (S.card : ℝ) ≤ 4 * Fintype.card ι := by
    have h1 : S.card ≤ Fintype.card (ι × Fin 4) := hSu ▸ card_image_le
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at h1
    exact_mod_cast h1
  have hcard1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hSV : ∀ v ∈ S, ∑ k, v k ^ 2 ≤ V := by
    intro v hv
    rw [hSu] at hv
    obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.1 hv
    refine (sum_le_sum fun k _ => ?_).trans (hV i)
    have h1 : (w i k).re ^ 2 ≤ ‖w i k‖ ^ 2 := sq_le_sq.2 (by simpa using abs_re_le_norm (w i k))
    have h2 : (w i k).im ^ 2 ≤ ‖w i k‖ ^ 2 := sq_le_sq.2 (by simpa using abs_im_le_norm (w i k))
    fin_cases j <;> simpa [u]
  obtain ⟨s, hs, hsS⟩ := exists_signs_sum_le hS hSV
  refine ⟨s, hs, fun i => ?_⟩
  set B := √(2 * Real.log (4 * Fintype.card ι)) * √V with hB
  have hv : ∀ j : Fin 4, ∑ k, s k * u (i, j) k ≤ B := fun j => by
    refine (hsS (u (i, j)) (hSu ▸ mem_image_of_mem u (mem_univ (i, j)))).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hcard) zero_le_two
  have hre : |(∑ k, (s k : ℂ) * w i k).re| ≤ B := by
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
    exact abs_le'.2 ⟨by simpa [u] using hv 0, by simpa [u] using hv 1⟩
  have him : |(∑ k, (s k : ℂ) * w i k).im| ≤ B := by
    simp only [Complex.im_sum, Complex.im_ofReal_mul]
    exact abs_le'.2 ⟨by simpa [u] using hv 2, by simpa [u] using hv 3⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans (le_of_eq ?_))
  rw [hB]
  ring

/-- Every point of the unit circle is within `2 * π / J` of a `J`-th root of unity. -/
private theorem exists_root_near {J : ℕ} (hJ : 0 < J) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ l : Fin J, ‖z - cexp ((2 * π * l / J : ℝ) * I)‖ ≤ 2 * π / J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hπ := Real.pi_pos
  obtain ⟨t, ht0, ht1, hzt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 2 * π ∧ z = cexp (t * I) := by
    have h1 : z = cexp (arg z * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rcases le_or_gt 0 (arg z) with h | h
    · exact ⟨arg z, h, by linarith [Complex.arg_le_pi z], h1⟩
    · refine ⟨arg z + 2 * π, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_⟩
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← h1]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
  have hx0 : 0 ≤ t * J / (2 * π) := by positivity
  have hxJ : t * J / (2 * π) < J := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨⟨⌊t * J / (2 * π)⌋₊, (Nat.floor_lt hx0).2 hxJ⟩, ?_⟩
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one (t * J / (2 * π))
  change ‖z - cexp ((2 * π * (⌊t * J / (2 * π)⌋₊ : ℕ) / J : ℝ) * I)‖ ≤ 2 * π / J
  set l := ⌊t * J / (2 * π)⌋₊
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have h3 : 0 ≤ t - 2 * π * l / J := by
    rw [sub_nonneg, div_le_iff₀ hJ0]
    linarith
  have h4 : t - 2 * π * l / J ≤ 2 * π / J := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hJ0]
    linarith
  have h5 : z - cexp ((2 * π * l / J : ℝ) * I) = cexp ((2 * π * l / J : ℝ) * I) *
      (cexp (I * (t - 2 * π * l / J : ℝ)) - 1) := by
    rw [hzt, mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h5, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((Real.norm_of_nonneg h3).trans_le h4)

/-- A number of the unit disc is the midpoint of two numbers of modulus one. -/
private theorem exists_norm_add_eq_one {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ v : ℂ, ‖v‖ ^ 2 = 1 - ‖c‖ ^ 2 ∧ ‖c + v‖ = 1 ∧ ‖c - v‖ = 1 := by
  have hd : 0 ≤ 1 - ‖c‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg c) hc)
  have hss := Real.sq_sqrt hd
  set y := √(1 - ‖c‖ ^ 2)
  have hu : ‖cexp (arg c * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hunit : ∀ x : ℝ, x ^ 2 = 1 - ‖c‖ ^ 2 → ‖c + x * I * cexp (arg c * I)‖ = 1 := fun x hx => by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I c]
    rw [← add_mul, norm_mul, hu, mul_one, Complex.norm_add_mul_I, hx]
    simp
  refine ⟨y * I * cexp (arg c * I), ?_, hunit y hss, ?_⟩
  · rw [norm_mul, norm_mul, hu, norm_I, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hss]
  · simpa [sub_eq_add_neg] using hunit (-y) (by rw [neg_sq, hss])

theorem exists_unimodular_rounding {n : ℕ} (c : Fin (n + 1) → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) {V : ℝ}
    (hV : ∑ k, (1 - ‖c k‖ ^ 2) ≤ V) :
    ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ k, a k * z ^ (k : ℕ) - ∑ k, c k * z ^ (k : ℕ)‖ ≤
        2 * √(2 * Real.log (4 * ((n : ℝ) + 1) ^ 2)) * √V + 7 := by
  choose v hv1 hv2 hv3 using fun k => exists_norm_add_eq_one (hc k)
  have hvle : ∀ k, ‖v k‖ ≤ 1 := fun k => by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hv1]
    exact sub_le_self _ (sq_nonneg _)
  -- choose the signs of the `v k` for the values at the `(n + 1) ^ 2`-th roots of unity
  have hJ0 : 0 < (n + 1) ^ 2 := by positivity
  have : Nonempty (Fin ((n + 1) ^ 2)) := ⟨⟨0, hJ0⟩⟩
  let ζ : Fin ((n + 1) ^ 2) → ℂ := fun l => cexp ((2 * π * l / ((n + 1) ^ 2 : ℕ) : ℝ) * I)
  have hζ : ∀ l, ‖ζ l‖ = 1 := fun l => Complex.norm_exp_ofReal_mul_I _
  obtain ⟨s, hs, hsb⟩ := exists_signs_norm_sum_le (fun l k => v k * ζ l ^ (k : ℕ)) (V := V)
    fun l => by simpa only [norm_mul, norm_pow, hζ, one_pow, mul_one, hv1] using hV
  refine ⟨fun k => c k + s k * v k, fun k => ?_, fun z hz => ?_⟩
  · rcases hs k with h | h
    · simpa [h] using hv2 k
    · simpa [h, sub_eq_add_neg] using hv3 k
  obtain ⟨l, hl⟩ := exists_root_near hJ0 hz
  have h1 : ∑ k, (c k + s k * v k) * z ^ (k : ℕ) - ∑ k, c k * z ^ (k : ℕ) =
      ∑ k, (s k : ℂ) * (v k * ζ l ^ (k : ℕ)) +
        ∑ k, (s k : ℂ) * v k * (z ^ (k : ℕ) - ζ l ^ (k : ℕ)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h2 := hsb l
    rw [Fintype.card_fin] at h2
    push_cast at h2
    exact h2
  · have hterm : ∀ k ∈ (univ : Finset (Fin (n + 1))),
        ‖(s k : ℂ) * v k * (z ^ (k : ℕ) - ζ l ^ (k : ℕ))‖ ≤
          ((n : ℝ) + 1) * (2 * π / ((n + 1) ^ 2 : ℕ)) := by
      intro k _
      have hsk : ‖(s k : ℂ)‖ = 1 := by rcases hs k with h | h <;> simp [h]
      have hpow := NormedSpace.norm_pow_sub_pow_le z (ζ l) k
      rw [hz, hζ, max_self, one_pow, mul_one] at hpow
      rw [norm_mul, norm_mul, hsk, one_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hvle k)).trans (hpow.trans ?_)
      gcongr
      exact_mod_cast k.is_lt.le
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h6 : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (2 * π / ((n : ℝ) + 1) ^ 2)) = 2 * π := by
      field_simp
    rw [h6]
    linarith [Real.pi_lt_d2]

end MathlibExt.Analysis.UltraflatPolynomials
