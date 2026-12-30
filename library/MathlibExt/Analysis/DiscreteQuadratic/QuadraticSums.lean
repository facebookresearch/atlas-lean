/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DiscreteQuadratic.PhaseRecurrence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Large quadratic sums on integer intervals
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset MetaMathlibExt

/-- The real Fourier character with values coerced to the complex numbers. -/
def phase : AddChar ℝ ℂ := Circle.coeHom.compAddChar Real.fourierChar

/-- The Fourier character has modulus one by `Complex.norm_exp_ofReal_mul_I`. -/
lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The Fourier character is trivial on the integers by `Circle.exp_two_pi_mul_int`. -/
lemma phase_int (n : ℤ) : phase n = 1 := by
  change ((Circle.exp (2 * Real.pi * (n : ℝ))) : ℂ) = 1
  rw [Circle.exp_two_pi_mul_int, Circle.coe_one]

private lemma chord (a : ℝ) : 4 * distToNearestInt a ≤ ‖phase a - 1‖ := by
  let b := a - round a
  have hb : |b| ≤ 1 / 2 := abs_sub_round a
  have h : phase b = phase a := by
    calc
      _ = phase b * phase (round a) := by rw [phase_int, mul_one]
      _ = _ := by rw [← AddChar.map_add_eq_mul, show b + (round a : ℝ) = a by simp [b]]
  rw [← h]
  change 4 * |b| ≤ ‖Complex.exp (↑(2 * Real.pi * b) * Complex.I) - 1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * Real.pi * b / 2 = Real.pi * b by ring]
  have hπ := Real.pi_pos
  have hsin := Real.mul_abs_le_abs_sin (show |Real.pi * b| ≤ Real.pi / 2 by
    rw [abs_mul, abs_of_pos hπ]; nlinarith)
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hsin
  linarith

/-- A geometric sum over an integer interval, with no exception at integral frequency. -/
private lemma linear_sum (a : ℝ) (l u : ℤ) :
    distToNearestInt a * ‖∑ x ∈ Icc l u, phase (a * x)‖ ≤ 1 := by
  let f := fun j : ℕ => phase (a * ((l : ℝ) + j))
  have hf (j : ℕ) : ‖f j‖ = 1 := norm_phase _
  have h (n : ℕ) : (phase a - 1) * ∑ j ∈ range n, f j = f n - f 0 := by
    rw [mul_sum, ← sum_range_sub f n]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    rw [sub_mul, one_mul, ← AddChar.map_add_eq_mul]
    push_cast
    ring_nf
  rw [Int.Icc_eq_finset_map, sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    Int.cast_add, Int.cast_natCast]
  let n := (u + 1 - l).toNat
  change distToNearestInt a * ‖∑ j ∈ range n, f j‖ ≤ 1
  have he := mul_le_mul_of_nonneg_right (chord a) (norm_nonneg (∑ j ∈ range n, f j))
  rw [← norm_mul, h] at he
  have hb := norm_sub_le (f n) (f 0)
  rw [hf, hf] at hb
  linarith

open scoped ComplexConjugate

/-- The subtraction law `AddChar.map_sub_eq_div` for the Fourier character, with inversion
written as complex conjugation via `Circle.coe_inv_eq_conj`. -/
lemma phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  change (Real.fourierChar (x - y) : ℂ) = Real.fourierChar x * conj (Real.fourierChar y : ℂ)
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

private def lagSum (a : ℝ) (l u h : ℤ) : ℂ :=
  ∑ z ∈ Icc (max l (l - h)) (min u (u - h)), phase (2 * a * h * z)

private lemma correlation (a b : ℝ) (l u : ℤ) (M : ℕ)
    (hl : -(2 * (M : ℤ)) ≤ l) (hu : u ≤ 2 * (M : ℤ)) :
    ‖∑ z ∈ Icc l u, phase (a * z ^ 2 + b * z)‖ ^ 2 ≤
      ∑ h ∈ Icc (-(4 * (M : ℤ))) (4 * M), ‖lagSum a l u h‖ := by
  let I := Icc l u
  let H := Icc (-(4 * (M : ℤ))) (4 * M)
  let f (z : ℤ) := phase (a * z ^ 2 + b * z)
  let F (p : ℤ × ℤ) := f p.1 * conj (f p.2)
  let diff (p : ℤ × ℤ) := p.1 - p.2
  have hd : ∀ p ∈ I ×ˢ I, diff p ∈ H := by
    simp only [I, H, diff, mem_product, mem_Icc]
    intros
    omega
  have hs : ‖∑ z ∈ I, f z‖ ^ 2 = ‖∑ p ∈ I ×ˢ I, F p‖ := by
    rw [sum_product I I F]
    dsimp only [F]
    rw [← sum_mul_sum I I f (fun y => conj (f y)), ← map_sum (starRingEnd ℂ) f I,
      norm_mul, Complex.norm_conj, sq]
  rw [hs, ← sum_fiberwise_of_maps_to hd]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  have hf : (∑ p ∈ I ×ˢ I with diff p = h, F p) = phase (a * h ^ 2 + b * h) * lagSum a l u h := by
    unfold lagSum
    rw [mul_sum]
    refine sum_bij' (fun p _ => p.2) (fun z _ => (z + h, z)) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_product, I, mem_Icc, diff]; intros; omega
    · simp only [mem_filter, mem_product, I, mem_Icc, diff]; intros; omega
    · rintro ⟨x, y⟩ hp
      have he : x - y = h := (mem_filter.mp hp).2
      exact Prod.ext (by dsimp; omega) rfl
    · intros; rfl
    · rintro ⟨x, y⟩ hp
      have he : x - y = h := (mem_filter.mp hp).2
      dsimp only [F, f]
      rw [← phase_sub, ← AddChar.map_add_eq_mul, ← he]
      push_cast
      ring_nf
  rw [hf, norm_mul, norm_phase, one_mul]

private lemma lag_bound (a : ℝ) (l u h : ℤ) (M : ℕ) (hM : 0 < M)
    (hl : -(2 * (M : ℤ)) ≤ l) (hu : u ≤ 2 * (M : ℤ)) :
    ‖lagSum a l u h‖ ≤ 5 * M := by
  unfold lagSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  exact_mod_cast (show (min u (u - h) + 1 - max l (l - h)).toNat ≤ 5 * M by omega)

private lemma lag_minor (a σ : ℝ) (l u h : ℤ) (hs : 0 < σ)
    (hh : σ < distToNearestInt (h * (2 * a))) : ‖lagSum a l u h‖ ≤ 1 / σ := by
  rw [mul_comm (h : ℝ)] at hh
  rw [le_div_iff₀ hs, mul_comm]
  exact (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)).trans (linear_sum _ _ _)

private lemma quadratic_coefficient (a b τ : ℝ) (M : ℕ) (l u : ℤ) (ht : 0 < τ)
    (ht' : τ ≤ 1) (hM : 80000 ≤ τ ^ 4 * M)
    (hl : -(2 * (M : ℤ)) ≤ l) (hu : u ≤ 2 * (M : ℤ))
    (hs : τ * M ≤ ‖∑ z ∈ Icc l u, phase (a * z ^ 2 + b * z)‖) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q * τ ^ 2 ≤ 1280 ∧
      |a - p / (q : ℝ)| * (M : ℝ) ^ 2 * τ ^ 4 ≤ 800 := by
  have hm : 0 < M := Nat.pos_of_ne_zero (by intro hh; norm_num [hh] at hM)
  have hm' : 0 < (M : ℝ) := by positivity
  let H := Icc (-(4 * (M : ℤ))) (4 * M)
  let ρ := τ ^ 2 / 40
  let σ := 20 / (τ ^ 2 * M)
  let P := fun h : ℤ => distToNearestInt (h * (2 * a)) ≤ σ
  let F := fun h => ‖lagSum a l u h‖
  have hσ : 0 < σ := by unfold σ; positivity
  have hρ : 100 * σ ≤ ρ := by
    unfold σ ρ
    field_simp
    nlinarith
  have hT : 100 ≤ ρ * ((4 * M : ℕ) : ℝ) := by
    unfold ρ
    push_cast
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht.le ht' (by decide : 2 ≤ 4)) hm'.le
    linarith
  have hS : ρ * ((4 * M : ℕ) : ℝ) ≤ (H.filter P).card := by
    have h₁ : ∑ h ∈ H.filter P, F h ≤ (H.filter P).card * (5 * (M : ℝ)) := by
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul (H.filter P) F (5 * (M : ℝ))
        (fun h _ => lag_bound a l u h M hm hl hu)
    have h₂ : ∑ h ∈ H.filter (fun h => ¬P h), F h ≤ 9 * (M : ℝ) * (1 / σ) := by
      refine (sum_le_card_nsmul _ F (1 / σ) fun h hh =>
        lag_minor a σ l u h hσ (lt_of_not_ge (mem_filter.mp hh).2)).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hH : H.card ≤ 9 * M := by unfold H; rw [Int.card_Icc]; omega
      exact_mod_cast (card_filter_le H (fun h => ¬P h)).trans hH
    have h₃ : (τ * M) ^ 2 ≤ ∑ h ∈ H, F h :=
      (pow_le_pow_left₀ (by positivity) hs 2).trans (correlation a b l u M hl hu)
    rw [← sum_filter_add_sum_filter_not H P F] at h₃
    have h₄ := h₃.trans (add_le_add h₁ h₂)
    have h₅ : 1 / σ = τ ^ 2 * M / 20 := by unfold σ; rw [one_div, inv_div]
    rw [h₅] at h₄
    apply le_of_mul_le_mul_right _ hm'
    unfold ρ
    push_cast
    nlinarith [sq_nonneg (τ * M)]
  obtain ⟨r, hq, hr⟩ := recurrence (2 * a) ρ σ (4 * M) (H.filter P) hσ.le hρ hT hS (by
    intro h hh
    obtain ⟨hh, hP⟩ := mem_filter.mp hh
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hh
    exact ⟨by omega, hP⟩)
  refine ⟨r.num, 2 * r.den, by have := r.den_pos; omega, ?_, ?_⟩
  · unfold ρ at hq
    push_cast
    linarith
  · have he : (r.num : ℝ) / ((2 * r.den : ℕ) : ℝ) = (r : ℝ) / 2 := by
      rw [Rat.cast_def]
      push_cast
      ring
    rw [he, show a - (r : ℝ) / 2 = (2 * a - r) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold ρ σ at hr
    push_cast at hr
    field_simp at hr
    linarith

/-- For real `t`, the character differs from one by at most `8 |t|`, by
`Real.norm_exp_I_mul_ofReal_sub_one_le` and `Real.pi_le_four`. -/
lemma norm_phase_sub_one (t : ℝ) : ‖phase t - 1‖ ≤ 8 * |t| := by
  change ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1‖ ≤ _
  rw [mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

private lemma shift_sum (f : ℤ → ℂ) (hf : ∀ z, ‖f z‖ = 1) (l u : ℤ) (q : ℕ) :
    ‖(∑ z ∈ Icc l u, f (z + q)) - ∑ z ∈ Icc l u, f z‖ ≤ 2 * (q : ℝ) := by
  let I := Icc l u
  let J := Icc (l + q) (u + q)
  have hshift : (∑ z ∈ Icc l u, f (z + q)) = ∑ z ∈ J, f z := by
    dsimp only [J]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_add', add_right_comm u 1, Ico_add_one_right_eq_Icc]
  have hin (S : Finset ℤ) (b : ℤ) (h : S ⊆ Ico b (b + q)) : ‖∑ z ∈ S, f z‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hf, sum_const, nsmul_eq_mul, mul_one]
    have hc := card_le_card h
    rw [Int.card_Ico] at hc
    exact_mod_cast (show S.card ≤ q by omega)
  have h₁ : ‖∑ z ∈ J \ I, f z‖ ≤ q := by
    apply hin _ (u + 1)
    intro z
    simp only [I, J, mem_sdiff, mem_Icc, mem_Ico]
    omega
  have h₂ : ‖∑ z ∈ I \ J, f z‖ ≤ q := by
    apply hin _ l
    intro z
    simp only [I, J, mem_sdiff, mem_Icc, mem_Ico]
    omega
  rw [hshift, ← sum_inter_add_sum_sdiff J I f, ← sum_inter_add_sum_sdiff I J f,
    inter_comm J I, add_sub_add_left_eq_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private lemma phase_increment (a b : ℝ) (p : ℤ) (q M : ℕ) (hq : 0 < q) (hqm : q ≤ M)
    (z : ℤ) (hz : |(z : ℝ)| ≤ 2 * M) :
    ‖phase (q * b) * phase (a * z ^ 2 + b * z) -
      phase (a * (((z + q : ℤ) : ℝ)) ^ 2 + b * ((z + q : ℤ) : ℝ))‖ ≤
      40 * M * q * |a - p / (q : ℝ)| := by
  let v := q * b + (a * z ^ 2 + b * z)
  let t := (a - p / (q : ℝ)) * q * (2 * z + (q : ℝ))
  have he : a * (((z + q : ℤ) : ℝ)) ^ 2 + b * ((z + q : ℤ) : ℝ) =
      v + t + ((p * (2 * z + q) : ℤ) : ℝ) := by
    unfold v t
    push_cast
    field_simp
    ring
  rw [← AddChar.map_add_eq_mul, he, AddChar.map_add_eq_mul _ (v + t), phase_int, mul_one,
    AddChar.map_add_eq_mul _ v t]
  change ‖phase v - phase v * phase t‖ ≤ _
  rw [← mul_one_sub, norm_mul, norm_phase, one_mul, norm_sub_rev]
  apply (norm_phase_sub_one t).trans
  have ht : |2 * (z : ℝ) + q| ≤ 5 * (M : ℝ) := by
    have h := abs_add_le (2 * (z : ℝ)) (q : ℝ)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)] at h
    linarith [show (q : ℝ) ≤ M by exact_mod_cast hqm]
  unfold t
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
  calc
    _ ≤ 8 * (|a - p / (q : ℝ)| * q * (5 * (M : ℝ))) := by gcongr
    _ = _ := by ring

private lemma linear_coefficient (a b : ℝ) (p : ℤ) (q M : ℕ) (hq : 0 < q)
    (hqm : q ≤ M) (l u : ℤ) (hl : -(2 * (M : ℤ)) ≤ l) (hu : u ≤ 2 * (M : ℤ)) :
    4 * distToNearestInt (q * b) * ‖∑ z ∈ Icc l u, phase (a * z ^ 2 + b * z)‖ ≤
      q * (200 * (M : ℝ) ^ 2 * |a - p / (q : ℝ)| + 2) := by
  let f (z : ℤ) := phase (a * z ^ 2 + b * z)
  let I := Icc l u
  let A := ∑ z ∈ I, f z
  let D := ∑ z ∈ I, f (z + q)
  let B := 40 * M * q * |a - p / (q : ℝ)|
  have h₁ : ‖phase (q * b) * A - D‖ ≤ 5 * M * B := by
    unfold A D
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ I, B := by
        apply norm_sum_le_of_le
        intro z hz
        obtain ⟨h₁, h₂⟩ := mem_Icc.mp hz
        apply phase_increment a b p q M hq hqm z
        rw [abs_le]
        exact_mod_cast (show -(2 * (M : ℤ)) ≤ z ∧ z ≤ 2 * M by omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by unfold B; positivity)
        exact_mod_cast (show I.card ≤ 5 * M by unfold I; rw [Int.card_Icc]; omega)
  have h₂ : ‖D - A‖ ≤ 2 * (q : ℝ) := shift_sum f (fun _ => norm_phase _) l u q
  refine (mul_le_mul_of_nonneg_right (chord (q * b)) (norm_nonneg A)).trans ?_
  rw [← norm_mul, sub_mul, one_mul]
  rw [← sub_add_sub_cancel (phase (q * b) * A) D A]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold B
  exact le_of_eq (by ring)

/-- Let `C = 10^8`, `0 < τ ≤ 1` and `τ^20 M ≥ C`. If the sum of `phase (a z² + b z)`
over an integer interval `[l,u]` in `[-2M,2M]` has modulus at least `τ M`, there are integers
`p` and `0 < q ≤ C / τ²` with `|a - p/q| M² τ⁴ ≤ C` and `distToNearestInt (q b) M τ⁷ ≤ C`. -/
lemma inverse_quadratic :
    let C : ℝ := 100000000
    ∀ (a b τ : ℝ) (M : ℕ) (l u : ℤ), 0 < τ → τ ≤ 1 → C ≤ τ ^ 20 * M →
      -(2 * (M : ℤ)) ≤ l → u ≤ 2 * (M : ℤ) →
      τ * M ≤ ‖∑ z ∈ Icc l u, phase (a * z ^ 2 + b * z)‖ →
      ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q * τ ^ 2 ≤ C ∧
        |a - p / (q : ℝ)| * (M : ℝ) ^ 2 * τ ^ 4 ≤ C ∧
        distToNearestInt (q * b) * M * τ ^ 7 ≤ C := by
  dsimp only
  intro a b τ M l u ht ht' hM hl hu hs
  have hm : 80000 ≤ τ ^ 4 * M := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht' (by decide : 4 ≤ 20))
      (by positivity : (0 : ℝ) ≤ M)
    linarith
  obtain ⟨p, q, hq, hq', he⟩ := quadratic_coefficient a b τ M l u ht ht' hm hl hu hs
  refine ⟨p, q, hq, by linarith, by linarith, ?_⟩
  have hqm : q ≤ M := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht' (by decide : 2 ≤ 4))
      (by positivity : (0 : ℝ) ≤ M)
    have h : (q : ℝ) ≤ M := le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos ht)
    exact_mod_cast h
  have hd : 0 ≤ distToNearestInt (q * b) := abs_nonneg _
  have h := (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 4 * distToNearestInt (q * b))).trans
      (linear_coefficient a b p q M hq hqm l u hl hu)
  have h₁ : (200 * (M : ℝ) ^ 2 * |a - p / (q : ℝ)| + 2) * τ ^ 4 ≤ 160002 := by
    linarith [pow_le_one₀ ht.le ht' (n := 4)]
  have h₂ := mul_le_mul hq' h₁ (by positivity) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 6)]

end

end MathlibExt.Analysis.DiscreteQuadratic
