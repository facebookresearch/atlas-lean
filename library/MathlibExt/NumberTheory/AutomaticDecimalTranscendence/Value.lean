/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.IntegralBound
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Decay
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Orbit
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Substitution

/-!
# Comparing the size bounds

A polynomial of length `H` in the substitution variable, multiplied by monomials of degree
at most `D`, has denominator dividing the common denominator to the power `H + D`, apart
from its fixed coefficients. The integral norm therefore rules out vanishing through order
`[K:ℚ] (H + D)` for a nonzero coefficient vector on the monomial basis.
-/

open Filter Finset Module
open scoped Polynomial RatFunc PowerSeries Topology

namespace AutomaticDecimalTranscendence

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [Field K] [CharZero K] [FiniteDimensional ℚ K]

private theorem monomial_bounds (a : σ → ℕ) (d : ℕ) (ha : ∀ s, a s ≤ d)
    (Y : σ → ℚ) (D : ℕ) (hy : ∀ s, |(Y s : ℝ)| ≤ 2)
    (hi : ∀ s, IsIntegral ℤ ((D : ℚ) * Y s)) :
    |((∏ s, Y s ^ a s : ℚ) : ℝ)| ≤ 2 ^ (Fintype.card σ * d) ∧
      IsIntegral ℤ ((D : ℚ) ^ (Fintype.card σ * d) * ∏ s, Y s ^ a s) := by
  constructor
  · push_cast
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ : σ, (2 : ℝ) ^ d := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro s _
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hy s) _).trans
          (pow_le_pow_right₀ (by norm_num) (ha s))
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, Nat.mul_comm]
  · have hp : (D : ℚ) ^ (Fintype.card σ * d) = ∏ _ : σ, (D : ℚ) ^ d := by
      rw [prod_const, card_univ, ← pow_mul, Nat.mul_comm]
    rw [hp, ← prod_mul_distrib]
    refine IsIntegral.prod _ fun s _ => ?_
    have he : (D : ℚ) ^ d * Y s ^ a s = (D : ℚ) ^ (d - a s) * ((D : ℚ) * Y s) ^ a s := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ha s)]
    rw [he]
    exact ((isIntegral_natCast D).pow _).mul ((hi s).pow _)

private theorem product_bounds {d H : ℕ} (r : Fin H) (z y : ℚ) (D : ℕ)
    (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 / 2) (he : (D : ℚ) * z = 1)
    (hy : |(y : ℝ)| ≤ 2 ^ d) (hi : IsIntegral ℤ ((D : ℚ) ^ d * y)) :
    |((y * z ^ r.val : ℚ) : ℝ)| ≤ 2 ^ d ∧
      IsIntegral ℤ (((D ^ (H + d) : ℕ) : ℚ) * (y * z ^ r.val)) := by
  constructor
  · rw [Rat.cast_mul, Rat.cast_pow, abs_mul, abs_pow, abs_of_nonneg hz.1]
    have hs : (z : ℝ) ^ r.val ≤ 1 := pow_le_one₀ hz.1 (hz.2.trans (by norm_num))
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hy
  · have h : (D : ℚ) ^ H * z ^ r.val = (D : ℚ) ^ (H - r.val) := by
      calc
        _ = (D : ℚ) ^ (H - r.val) * ((D : ℚ) * z) ^ r.val := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel r.isLt.le]
        _ = _ := by rw [he, one_pow, mul_one]
    rw [Nat.cast_pow, pow_add, mul_comm y, mul_mul_mul_comm, h]
    exact ((isIntegral_natCast D).pow _).mul hi

private theorem norm_lower (ρ : K →+* ℝ) {H d : ℕ} (b : ι → Fin H → K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℚ) (y : ι → ℚ) (D : ℕ),
      (0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 / 2) → (D : ℚ) * z = 1 →
      (∀ i, |(y i : ℝ)| ≤ 2 ^ d) → (∀ i, IsIntegral ℤ ((D : ℚ) ^ d * y i)) →
      (∑ i, (y i : K) * ∑ r, b i r * (z : K) ^ r.val) ≠ 0 →
      (z : ℝ) ^ (finrank ℚ K * (H + d)) ≤
        C * |∑ i, (y i : ℝ) * ∑ r, ρ (b i r) * (z : ℝ) ^ r.val| := by
  let c := Function.uncurry b
  obtain ⟨C, hc, hC⟩ := integral_bound ρ c (2 ^ d) (by positivity)
  refine ⟨C, hc, ?_⟩
  intro z y D hz he hy hi hn
  let q (j : ι × Fin H) := y j.1 * z ^ j.2.val
  have hq (j : ι × Fin H) := product_bounds j.2 z (y j.1) D hz he (hy j.1) (hi j.1)
  have hx : ∑ j, c j * (q j : K) = ∑ i, (y i : K) * ∑ r, b i r * (z : K) ^ r.val := by
    rw [Fintype.sum_prod_type]
    simp only [c, Function.uncurry, q, Rat.cast_mul, Rat.cast_pow, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro r _
    ring
  have hd : D ≠ 0 := by rintro rfl; simp at he
  have h := hC q (D ^ (H + d)) (pow_ne_zero _ hd) (fun j => (hq j).1)
    (fun j => (hq j).2) (hx ▸ hn)
  rw [hx, map_sum] at h
  simp only [map_mul, map_ratCast, map_sum, map_pow, Nat.cast_pow, ← pow_mul] at h
  let N := finrank ℚ K * (H + d)
  have he' : (D : ℝ) * (z : ℝ) = 1 := by exact_mod_cast he
  rw [Nat.mul_comm (H + d)] at h
  have h₀ : 0 ≤ (z : ℝ) ^ N := pow_nonneg hz.1 _
  have h' := mul_le_mul_of_nonneg_right h h₀
  rw [one_mul, mul_right_comm, mul_assoc C, ← mul_pow, he', one_pow, mul_one] at h'
  exact h'

omit [CharZero K] [FiniteDimensional ℚ K] in
private theorem decay_upper [Algebra K ℝ] (z : ℕ → ℚ)
    (hz : ∀ n, 0 ≤ (z n : ℝ) ∧ (z n : ℝ) ≤ 1 / 2) (y : ι → ℕ → ℚ)
    (B : ℝ) (hb : 0 ≤ B) (hy : ∀ i n, |(y i n : ℝ)| ≤ B)
    (w : ι → seriesPairs K (fun n => (z n : ℝ))) (N : ℕ)
    (hw : ∀ i k, k < N → PowerSeries.coeff k (w i).val.1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |∑ i, (y i n : ℝ) * (w i).val.2 n| ≤ C * (z n : ℝ) ^ N := by
  choose C hc hC using fun i => decay hz (w i) N (hw i)
  refine ⟨∑ i, B * C i, sum_nonneg (fun i _ => mul_nonneg hb (hc i)), fun n => ?_⟩
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hy i n) (hC i n) (abs_nonneg _) hb

/-- Let the positive rational points `z n ≤ 1/2` tend to zero and have natural reciprocals `D n`.
Let `Y` be rational rows of fixed finite width `card σ`, bounded in absolute value by two with
denominators dividing `D n`. Suppose `ℚ(X)` acts on rational sequence germs by substitution at
`z`. Choose a basis from the row monomials with exponents at most `d`, and a finite extension
`K` of `ℚ` embedded in `ℝ`. If the pairing of that basis with polynomials of length `H` over
`K` evaluated at `z n` agrees on a set in `hyperfilter ℕ` with its pairing with series over `K`
summable at `1/2` and at each `z n`, and these series have zero coefficients through degree
`[K:ℚ] (H + d * card σ)`, all the polynomial coefficients are zero. -/
public theorem vanishing_specialization [Algebra K ℝ] (inst : Algebra ℚ⟮X⟯ (SeqGerm ℚ))
    (z : ℕ → ℚ) (hz : ∀ n, 0 < (z n : ℝ) ∧ (z n : ℝ) ≤ 1 / 2)
    (ht : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 0))
    (he : ∀ p : ℚ[X], algebraMap ℚ⟮X⟯ (SeqGerm ℚ) (p : ℚ⟮X⟯) = seq fun n => p.eval (z n))
    (Y : σ → ℕ → ℚ) (hy : ∀ s n, |(Y s n : ℝ)| ≤ 2)
    (D : ℕ → ℕ) (hd : ∀ n, (D n : ℚ) * z n = 1)
    (hi : ∀ s n, IsIntegral ℤ ((D n : ℚ) * Y s n))
    {d H : ℕ} (B : BoxBasis ℚ⟮X⟯ (fun s => seq (Y s)) d) (b : Fin B.size → Fin H → K)
    (w : Fin B.size → seriesPairs K (fun n => (z n : ℝ)))
    (hw : ∀ i k, k < finrank ℚ K * (H + Fintype.card σ * d) + 1 →
      PowerSeries.coeff k (w i).val.1 = 0)
    (hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, ((∏ s, Y s n ^ B.exp i s : ℚ) : ℝ) * (w i).val.2 n =
      ∑ i, ((∏ s, Y s n ^ B.exp i s : ℚ) : ℝ) *
        ∑ r, algebraMap K ℝ (b i r) * (z n : ℝ) ^ r.val) : b = 0 := by
  let y := fun i n => ∏ s, Y s n ^ B.exp i s
  let l := Fintype.card σ * d
  let N := finrank ℚ K * (H + l)
  have hli : LinearIndependent ℚ⟮X⟯ (fun i => seq (y i)) := by
    have h (i : Fin B.size) : y i = ∏ s, Y s ^ B.exp i s := by
      funext n
      change _ = Pi.evalRingHom (fun _ : ℕ => ℚ) n (∏ s, Y s ^ B.exp i s)
      rw [map_prod]
      simp_rw [map_pow]
      rfl
    simp_rw [h, map_prod, map_pow]
    exact B.indep
  have hbound (i : Fin B.size) (n : ℕ) := monomial_bounds (B.exp i) d (B.le i)
    (fun s => Y s n) (D n) (fun s => hy s n) (fun s => hi s n)
  have hz' (n : ℕ) := And.intro (hz n).1.le (hz n).2
  obtain ⟨C, hc, hC⟩ := decay_upper z hz' y (2 ^ l) (by positivity)
    (fun i n => (hbound i n).1) w (N + 1) hw
  obtain ⟨A, ha, hA⟩ := norm_lower (d := l) (algebraMap K ℝ) b
  have hsmall := (ht.const_mul (A * C)).eventually_lt_const (show A * C * 0 < 1 by simp)
  have hf : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  by_contra hb
  obtain ⟨n, hn, hvn, hs⟩ := ((nonzero_specialization inst z he y hli b hb).and
    (hv.and (hsmall.filter_mono hf))).exists
  have hlow := hA (z n) (fun i => y i n) (D n) (hz' n) (hd n)
    (fun i => (hbound i n).1) (fun i => (hbound i n).2) hn
  change ∑ i, (y i n : ℝ) * (w i).val.2 n = ∑ i, (y i n : ℝ) *
    ∑ r, algebraMap K ℝ (b i r) * (z n : ℝ) ^ r.val at hvn
  rw [← hvn] at hlow
  have h := hlow.trans (mul_le_mul_of_nonneg_left (hC n) ha)
  change (z n : ℝ) ^ N ≤ A * (C * (z n : ℝ) ^ (N + 1)) at h
  exact h.not_gt (calc
    _ = A * C * (z n : ℝ) * (z n : ℝ) ^ N := by rw [pow_succ]; ring
    _ < 1 * (z n : ℝ) ^ N := mul_lt_mul_of_pos_right hs (pow_pos (hz n).1 _)
    _ = _ := one_mul _)

end AutomaticDecimalTranscendence
