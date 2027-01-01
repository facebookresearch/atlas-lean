/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.LyapunovExponent

/-!
# The column of the Green function

The column at the origin of the resolvent of the discrete Schrödinger operator with potential
`n ↦ v (x + n α)`, in terms of the Weyl functions, its exponential decay, and a pairing lemma
which gives the values of bounded solutions of the inhomogeneous equation.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The column at the origin of the Green function of the whole-line operator with potential
`n ↦ v (x + n α)`: the diagonal Green function times the product of `-weylM v α (x + j α) z` over
`0 ≤ j < n` at the site `n ≥ 0`, and times the product of `-weylM v (-α) (x - j α) z` over
`0 ≤ j < n` at the site `-n`. -/
noncomputable def greenCol (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℤ → ℂ
  | Int.ofNat n => greenG v α x z * ∏ j ∈ Finset.range n, -weylM v α (x + j * α) z
  | Int.negSucc n => greenG v α x z * ∏ j ∈ Finset.range (n + 1), -weylM v (-α) (x + j * -α) z

/-- At a site `n ≥ 0` the column `greenCol` is the diagonal Green function times the product of
`-weylM v α (x + j α) z` over `0 ≤ j < n`. -/
theorem greenCol_natCast (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) (n : ℕ) :
    greenCol v α x z n = greenG v α x z * ∏ j ∈ Finset.range n, -weylM v α (x + j * α) z := rfl

/-- At a site `-n` with `n ≥ 0` the column `greenCol` is the diagonal Green function times the
product of `-weylM v (-α) (x - j α) z` over `0 ≤ j < n`. -/
theorem greenCol_neg_natCast (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) (n : ℕ) :
    greenCol v α x z (-(n : ℤ)) =
      greenG v α x z * ∏ j ∈ Finset.range n, -weylM v (-α) (x + j * -α) z := by
  cases n with
  | zero => simp [greenCol]
  | succ n => rfl

/-- At the site `0` the column `greenCol` is the diagonal Green function. -/
theorem greenCol_zero (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : greenCol v α x z 0 = greenG v α x z := by
  have := greenCol_natCast v α x z 0
  simpa using this

section

variable {v : ℝ → ℝ} {B : ℝ}

/-- If `v` is bounded and `Im z > 0`, then the diagonal Green function has modulus at most
`1 / Im z`. -/
theorem norm_greenG_le (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖greenG v α x z‖ ≤ 1 / z.im := by
  have h1 : z.im ≤ ‖weylStar v α x z - weylM v α x z‖ := by
    have h2 : z.im ≤ -(weylStar v α x z - weylM v α x z).im := by
      simp only [weylStar, Complex.sub_im, Complex.ofReal_im]
      linarith [weylM_im_pos hB (-α) x hz, weylM_im_pos hB α x hz]
    exact h2.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  rw [greenG, norm_div, norm_one]
  gcongr

/-- Let `v` be bounded and let `Im z > 0`. The column `D = greenCol v α x z` satisfies, at every
integer `n`, that `D (n + 1) + D (n - 1) + (v (x + n α) - z) D n` is `1` if `n = 0` and `0`
otherwise. -/
theorem greenCol_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℤ) :
    greenCol v α x z (n + 1) + greenCol v α x z (n - 1) +
      ((v (x + n * α) : ℂ) - z) * greenCol v α x z n = if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
    have e1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    have e2 : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, greenCol_neg_natCast, greenCol_neg_natCast, greenCol_neg_natCast,
      ite_eq_right (by omega), Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
    have h := weylM_mul_eq hB (-α) (x + k * -α) hz
    rw [show x + k * -α + -α = x + ((k + 1 : ℕ) : ℝ) * -α by push_cast; ring] at h
    rw [show x + ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α = x + ((k + 1 : ℕ) : ℝ) * -α by push_cast; ring]
    linear_combination (greenG v α x z *
      ∏ j ∈ Finset.range k, -weylM v (-α) (x + j * -α) z) * h
  · have h1 := greenCol_natCast v α x z 1
    have h2 := greenCol_neg_natCast v α x z 1
    simp only [Nat.cast_one, Finset.prod_range_one, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    rw [zero_add, zero_sub, h1, h2, greenCol_zero, ite_eq_left rfl, Int.cast_zero, zero_mul,
      add_zero]
    have h3 := weylStar_sub_weylM_ne_zero hB α x hz
    have h4 : greenG v α x z * (weylStar v α x z - weylM v α x z) = 1 := by
      rw [greenG]; field_simp
    rw [← h4, weylStar]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
    have e1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [e1, e2, greenCol_natCast, greenCol_natCast, greenCol_natCast, ite_eq_right (by omega),
      Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
    have h := weylM_mul_eq hB α (x + k * α) hz
    rw [show x + k * α + α = x + ((k + 1 : ℕ) : ℝ) * α by push_cast; ring] at h
    rw [show x + ((((k + 1 : ℕ) : ℤ)) : ℝ) * α = x + ((k + 1 : ℕ) : ℝ) * α by push_cast; ring]
    linear_combination (greenG v α x z *
      ∏ j ∈ Finset.range k, -weylM v α (x + j * α) z) * h

/-- If `v` is bounded and `Im z > 0`, then `‖greenCol v α x z n‖ ≤ (1 / Im z) ^ (|n| + 1)` for every
integer `n`. -/
theorem norm_greenCol_le_pow (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℤ) :
    ‖greenCol v α x z n‖ ≤ (1 / z.im) ^ (n.natAbs + 1) := by
  have key : ∀ (β : ℝ) (k : ℕ), ‖greenG v α x z * ∏ j ∈ Finset.range k, -weylM v β (x + j * β) z‖ ≤
      (1 / z.im) ^ (k + 1) := by
    intro β k
    rw [norm_mul, norm_prod, pow_succ']
    refine mul_le_mul (norm_greenG_le hB α x hz) ?_ (by positivity) (by positivity)
    calc ∏ j ∈ Finset.range k, ‖-weylM v β (x + j * β) z‖
        ≤ ∏ _j ∈ Finset.range k, (1 / z.im) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          rw [norm_neg]
          exact norm_weylM_le hB β _ hz
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [greenCol_natCast, Int.natAbs_natCast]
    exact key α k
  · rw [greenCol_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact key (-α) k

/-- Let `v` be bounded and let `Im z > 0`. There are `K ≥ 0` and `0 ≤ r < 1` with
`‖greenCol v α x z n‖ ≤ K r ^ |n|` for all phases `x` and all integers `n`. -/
theorem exists_norm_greenCol_le (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ x n, ‖greenCol v α x z n‖ ≤ K * r ^ n.natAbs := by
  set ε : ℝ := min z.im 1 with hε
  have hε0 : 0 < ε := lt_min hz one_pos
  have hc : 0 < imLower ε (‖z‖ + B) :=
    imLower_pos hε0 (add_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB 0)))
  set c := imLower ε (‖z‖ + B) with hcdef
  set r : ℝ := √(1 / (1 + ε ^ 2)) with hr
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    have : 0 < ε ^ 2 := by positivity
    linarith
  refine ⟨1 / z.im * √(1 / (ε * c)), r, by positivity, Real.sqrt_nonneg _, hr1, fun x n ↦ ?_⟩
  have key : ∀ (β : ℝ) (k : ℕ), ‖greenG v α x z * ∏ j ∈ Finset.range k, -weylM v β (x + j * β) z‖ ≤
      1 / z.im * √(1 / (ε * c)) * r ^ k := by
    intro β k
    have h1 := prod_norm_sq_le (w := fun j ↦ z - v (x + ((j : ℝ) + 1) * β))
      (m := fun j ↦ weylM v β (x + j * β) z) hε0 hc k (fun j _ ↦ ?_)
      (fun j _ ↦ by simp [hε]) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have h2 : ∏ j ∈ Finset.range k, ‖-weylM v β (x + j * β) z‖ ≤ √(1 / (ε * c)) * r ^ k := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Finset.prod_pow, ← pow_mul, mul_comm k 2,
          pow_mul, hr, Real.sq_sqrt (by positivity)]
        simpa only [norm_neg] using h1
      rw [norm_mul, norm_prod, mul_assoc]
      exact mul_le_mul (norm_greenG_le hB α x hz) h2 (by positivity) (by positivity)
    · have h := weylM_mul_eq hB β (x + j * β) hz
      have e : x + j * β + β = x + ((j : ℝ) + 1) * β := by ring
      rw [e] at h
      push_cast
      exact h
    · exact imLower_le_im_weylM hB β _ hε0 (min_le_right _ _) (min_le_left _ _) le_rfl
    · refine (norm_weylM_le hB β (x + j * β) hz).trans ?_
      gcongr
      exact min_le_left _ _
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [greenCol_natCast, Int.natAbs_natCast]
    exact key α k
  · rw [greenCol_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact key (-α) k

/-- For `0 ≤ r < 1` the family `r ^ |n|`, `n ∈ ℤ`, is summable. -/
theorem summable_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun n : ℤ ↦ r ^ n.natAbs := by
  have h2 := summable_geometric_of_lt_one h0 h1
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h2
  · simpa using h2

/-- Let `v` be continuous and bounded. For every integer `n`, `greenCol v α x z n` is jointly
continuous in the phase `x ∈ ℝ` and the energy `z` in the upper half-plane. -/
theorem continuousOn_greenCol_prod (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) (n : ℤ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ greenCol v α p.1 p.2 n) (univ ×ˢ {z | 0 < z.im}) := by
  have hG := continuousOn_greenG_prod hv hB α
  have hM : ∀ (β t : ℝ), ContinuousOn (fun p : ℝ × ℂ ↦ weylM v β (p.1 + t) p.2)
      (univ ×ˢ {z | 0 < z.im}) := fun β t ↦
    (continuousOn_weylM_prod hv hB β).comp (f := fun p : ℝ × ℂ ↦ ((p.1 + t, p.2) : ℝ × ℂ))
      (by fun_prop) fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have key : ∀ (β : ℝ) (k : ℕ), ContinuousOn (fun p : ℝ × ℂ ↦ greenG v α p.1 p.2 *
      ∏ j ∈ Finset.range k, -weylM v β (p.1 + j * β) p.2) (univ ×ˢ {z | 0 < z.im}) := fun β k ↦
    hG.mul (continuousOn_finsetProd _ fun j _ ↦ (hM β (j * β)).neg)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [greenCol_natCast]
    exact key α k
  · simp only [greenCol_neg_natCast]
    exact key (-α) k

end

/-- **Pairing lemma.** Let `V : ℤ → ℂ` be bounded. Let `D : ℤ → ℂ` be absolutely summable, with
`D (k + 1) + D (k - 1) + V k * D k` equal to `1` for `k = 0` and to `0` for every other `k`. Let
`h : ℤ → ℂ` be bounded, with `h (k + 1) + h (k - 1) + V k * h k` equal to `s` for `k = m` and to `0`
for every other `k`. Then `h 0 = s * D m`. -/
theorem eq_mul_of_bounded_solution {V : ℤ → ℂ} {B C : ℝ} (hV : ∀ k, ‖V k‖ ≤ B) {D h : ℤ → ℂ}
    {s : ℂ} {m : ℤ} (hD : Summable fun k ↦ ‖D k‖)
    (hDe : ∀ k, D (k + 1) + D (k - 1) + V k * D k = if k = 0 then 1 else 0)
    (hh : ∀ k, ‖h k‖ ≤ C) (hhe : ∀ k, h (k + 1) + h (k - 1) + V k * h k = if k = m then s else 0) :
    h 0 = s * D m := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hh 0)
  have hsh : ∀ i : ℤ, Summable fun k ↦ ‖D (k + i)‖ := fun i ↦
    (Equiv.addRight i).summable_iff.mpr hD
  have hs : ∀ i j : ℤ, Summable fun k ↦ h (k + i) * D (k + j) := by
    intro i j
    refine Summable.of_norm_bounded ((hsh j).mul_left C) fun k ↦ ?_
    rw [norm_mul]
    gcongr
    exact hh _
  have hs0 : Summable fun k ↦ V k * h k * D k := by
    refine Summable.of_norm_bounded (hD.mul_left (B * C)) fun k ↦ ?_
    rw [norm_mul, norm_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hV 0)
    gcongr
    · exact hV k
    · exact hh k
  have e1 : ∑' k, h (k + 1) * D (k + 0) = ∑' k, h (k + 0) * D (k + -1) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun k ↦ h (k + 0) * D (k + -1)]
    simp
  have e2 : ∑' k, h (k + -1) * D (k + 0) = ∑' k, h (k + 0) * D (k + 1) := by
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq fun k ↦ h (k + 0) * D (k + 1)]
    simp
  have e3 : ∑' k, (h (k + 1) * D (k + 0) + h (k + -1) * D (k + 0) + V k * h k * D k) = s * D m := by
    rw [tsum_eq_single m]
    · have := hhe m
      rw [ite_eq_left rfl] at this
      rw [← this, add_zero, ← sub_eq_add_neg]
      ring
    · intro k hk
      have := hhe k
      rw [ite_eq_right hk] at this
      rw [add_zero, ← sub_eq_add_neg]
      linear_combination D k * this
  have e4 : ∑' k, (h (k + 0) * D (k + -1) + h (k + 0) * D (k + 1) + V k * h k * D k) = h 0 := by
    rw [tsum_eq_single 0]
    · have := hDe 0
      rw [ite_eq_left rfl] at this
      simp only [zero_add, zero_sub, add_zero] at this ⊢
      linear_combination h 0 * this
    · intro k hk
      have := hDe k
      rw [ite_eq_right hk] at this
      rw [add_zero, ← sub_eq_add_neg]
      linear_combination h k * this
  rw [((hs 0 (-1)).add (hs 0 1)).tsum_add hs0, (hs 0 (-1)).tsum_add (hs 0 1)] at e4
  rw [((hs 1 0).add (hs (-1) 0)).tsum_add hs0, (hs 1 0).tsum_add (hs (-1) 0), e1, e2] at e3
  rw [← e4, e3]

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
