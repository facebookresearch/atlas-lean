/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GcdSumMoments.High.LogDifferences
import MathlibExt.NumberTheory.GcdSumMoments.High.Shift

/-!
# A fourth derivative bound for dyadic logarithmic sums

For natural numbers `M ≥ 1`, `B ≤ 2M`, real `t > 0` with `M ≤ 8t` and real `1 ≤ Q ≤ M`
with `t Q⁷ ≤ M⁴`, use shifts up to `Q` and then `Q²` to estimate the sum on `[M,B)`.
At both stages the short lags contribute harmonic sums.
-/

namespace MetaMathlibExt

open Real Finset
open scoped ComplexConjugate
open Complex (I)

noncomputable section

private def term (t : ℝ) (n : ℕ) := (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)

private lemma norm_term (t : ℝ) (n : ℕ) : ‖term t n‖ = 1 := by
  have he (r : ℝ) : ‖Complex.exp (-(r : ℂ) * I * t)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [term, norm_mul, he]
  simp

private lemma shift_sizes {M t Q h : ℝ} (hm : 1 ≤ M) (ht : 0 < t) (hq : 1 ≤ Q)
    (he : t * Q ^ 7 ≤ M ^ 4) (hh : h ≤ Q) (hf : M < t * h / M) :
    Q ^ 2 ≤ M ∧ ∀ j : ℝ, 1 ≤ j → j ≤ Q ^ 2 →
      j ≤ t * h * j / M ^ 2 ∧ t * h * j / M ^ 2 * (Q ^ 2) ^ 2 ≤ M ^ 2 := by
  have hm₀ := zero_lt_one.trans_le hm
  have hq₀ := zero_lt_one.trans_le hq
  have ha : M ^ 2 ≤ t * h := by rw [sq]; exact ((lt_div_iff₀ hm₀).mp hf).le
  have hb := ha.trans (mul_le_mul_of_nonneg_left hh ht.le)
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hm₀.le
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm₀)
    calc
      _ ≤ M ^ 2 * Q ^ 6 := by rw [← pow_mul]; gcongr; norm_num
      _ ≤ t * Q * Q ^ 6 := by gcongr
      _ = t * Q ^ 7 := by ring
      _ ≤ _ := he.trans_eq (by ring)
  intro j hj hj'
  have hj₀ := zero_lt_one.trans_le hj
  have hh₀ : 0 < h := pos_of_mul_pos_right ((sq_pos_of_pos hm₀).trans_le ha) ht.le
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm]
    gcongr
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ t * Q * Q ^ 2 * (Q ^ 2) ^ 2 := by gcongr
      _ = t * Q ^ 7 := by ring
      _ ≤ _ := he.trans_eq (by ring)

private lemma second_shift {M B h : ℕ} (hM : 1 ≤ M) (hB : B ≤ 2 * M)
    (hh : 1 ≤ h) (hhM : h ≤ M) {t Q : ℝ} (ht : 0 < t) (hq : 1 ≤ Q)
    (he : t * Q ^ 7 ≤ (M : ℝ) ^ 4) (hhq : (h : ℝ) ≤ Q) (hf : M < t * h / M) :
    ‖∑ n ∈ Ico M B, term t n * conj (term t (n + h))‖ * Q ≤ 200 * (1 + log M) * M := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hm₀ := zero_lt_one.trans_le hm
  have hl := log_nonneg hm
  have hq' := one_le_pow₀ hq (n := 2)
  obtain ⟨hqm, hs⟩ := shift_sizes hm ht hq he hhq hf
  let d (n : ℕ) := term t n * conj (term t (n + h))
  have hd (n : ℕ) (_ : n ∈ Ico M B) : ‖d n‖ ≤ 1 := by simp [d, norm_term]
  have H := norm_sum_Ico_sq_le_of_lag_bounds hB hq' hqm (by norm_num : (0 : ℝ) ≤ 2050)
    (by norm_num : (0 : ℝ) ≤ 400) d hd (by
      intro j hj hjq
      have hjm : j ≤ M := Nat.cast_le.mp (hjq.trans hqm)
      obtain ⟨hjg, hg⟩ := hs j (by exact_mod_cast hj) hjq
      let G := t * h * j / (M : ℝ) ^ 2
      let S := ∑ n ∈ Ico M (B - j), d n * conj (d (n + j))
      have hG : G ≤ (M : ℝ) ^ 2 :=
        (le_mul_of_one_le_right (by unfold G; positivity : 0 ≤ G) (one_le_pow₀ hq')).trans hg
      have H' := (norm_sum_log_differences hM ((Nat.sub_le B j).trans hB) hh hhM ht).2
        j hj hjm hG
      change if G ≤ M then ‖S‖ * G ≤ 2050 * M else ‖S‖ ≤ 400 * √G at H'
      split at H'
      · exact Or.inl ((mul_le_mul_of_nonneg_left hjg (norm_nonneg S)).trans H')
      · right
        have hb : √G * Q ^ 2 ≤ M := by
          apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hm₀.le
          rw [mul_pow, Real.sq_sqrt (by unfold G; positivity)]
          exact hg
        calc
          _ ≤ 400 * √G * Q ^ 2 := mul_le_mul_of_nonneg_right H' (sq_nonneg Q)
          _ ≤ _ := by rw [mul_assoc]; gcongr)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow]
  apply H.trans
  have hv : 8 * (1 + 2050 * (1 + log M) + 400) ≤ (200 * (1 + log M)) ^ 2 := by
    nlinarith [sq_nonneg (log M)]
  rw [mul_pow, mul_comm _ ((M : ℝ) ^ 2), mul_assoc, mul_comm _ ((M : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- **Fourth derivative bound for a logarithmic sum.** For positive integers $M$,
natural $B≤2M$, $t>0$ with $M≤8t$, and $1≤Q≤M$ with $tQ^7≤M^4$, the alternating
sum of $n^{-it}$ over $M≤n<B$ has squared modulus at most
$160000 M^2(1+\log M)/Q$. -/
public theorem norm_sum_alternating_log_sq {M B : ℕ} (hM : 1 ≤ M) (hB : B ≤ 2 * M)
    {t Q : ℝ} (ht : 0 < t) (hMt : M ≤ 8 * t) (hq : 1 ≤ Q) (hqm : Q ≤ M)
    (he : t * Q ^ 7 ≤ (M : ℝ) ^ 4) :
    ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)‖ ^ 2 * Q ≤
      160000 * (M : ℝ) ^ 2 * (1 + log M) := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hm₀ := zero_lt_one.trans_le hm
  have hl := log_nonneg hm
  have H := norm_sum_Ico_sq_le_of_lag_bounds hB hq hqm (by norm_num : (0 : ℝ) ≤ 16400)
    (by positivity : 0 ≤ 200 * (1 + log M)) (term t) (fun n _ => (norm_term t n).le) (by
      intro h hh hhq
      have hhM := Nat.cast_le.mp (hhq.trans hqm)
      have hb := (Nat.sub_le B h).trans hB
      rcases le_or_gt (t * h / M) (M : ℝ) with hf | hf
      · left
        let R := ‖∑ n ∈ Ico M (B - h), term t n * conj (term t (n + h))‖
        have hd : R * (t * h / M) ≤ 2050 * M :=
          (norm_sum_log_differences hM hb hh hhM ht).1 hf
        have hr : R * h ≤ 8 * (R * (t * h / M)) := by
          rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hm₀]
          calc
            _ ≤ R * h * (8 * t) := by unfold R; gcongr
            _ = _ := by ring
        exact hr.trans ((mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 8)).trans_eq
          (by ring))
      · exact Or.inr (second_shift hM hb hh hhM ht hq he hhq hf))
  apply H.trans
  have ha : 8 * (1 + 16400 * (1 + log M) + 200 * (1 + log M)) ≤ 160000 * (1 + log M) := by
    linarith
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (M : ℝ))]

end

end MetaMathlibExt
