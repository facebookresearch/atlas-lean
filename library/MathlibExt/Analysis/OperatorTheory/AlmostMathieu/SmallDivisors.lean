/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Liouville

/-!
# Small divisors

Lower bounds of the small divisors `e ^ (2 π i k α) - 1` for frequencies which are not well
approximated by rational numbers.
-/

@[expose] public section

open Filter Topology Complex Set

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- Every irrational number is well approximated at the coupling `1` in the sense of
`WellApprox`. -/
theorem wellApprox_one {α : ℝ} (hα : Irrational α) : WellApprox 1 α := by
  intro C N
  obtain ⟨m, hm⟩ := exists_nat_ge |C|
  obtain ⟨p, q, hq, hq0, hcop, hpq⟩ := exists_coprime_approx hα (max N m)
  refine ⟨p, q, (le_max_left _ _).trans hq, hq0, hcop, hpq, ?_⟩
  have hqpos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
  have hCq : |C| ≤ q := hm.trans (by exact_mod_cast (le_max_right N m).trans hq)
  rw [one_pow]
  calc C * (q : ℝ) ^ 10 * |α - p / q| ^ 8 ≤ |C| * (q : ℝ) ^ 10 * (1 / (q : ℝ) ^ 2) ^ 8 := by
        gcongr
        · exact le_abs_self C
    _ = |C| / (q : ℝ) ^ 6 := by field_simp
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc |C| ≤ q := hCq
          _ = (q : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (q : ℝ) ^ 6 := pow_le_pow_right₀ hq1 (by norm_num)

/- Distances of finitely many multiples of an irrational number to the integers. -/
private theorem exists_min_dist {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ c > 0, ∀ q : ℕ, q ≠ 0 → q < N → ∀ p : ℤ, c ≤ |(q : ℝ) * α - p| := by
  induction N with
  | zero => exact ⟨1, one_pos, fun q _ h ↦ absurd h (Nat.not_lt_zero q)⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨1, one_pos, fun q hq0 h ↦ absurd h (by omega)⟩
    · have hne : 0 < |(N : ℝ) * α - round ((N : ℝ) * α)| := by
        rw [abs_pos, sub_ne_zero]
        exact (hα.natCast_mul hN.ne').ne_int _
      refine ⟨min c |(N : ℝ) * α - round ((N : ℝ) * α)|, lt_min hc hne, fun q hq0 hq p ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h1 | rfl
      · exact (min_le_left _ _).trans (h q hq0 h1 p)
      · exact (min_le_right _ _).trans (round_le _ _)

private theorem mul_exp_neg_le (a x : ℝ) : a * x * Real.exp (-(a * x)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (a * x)]

private theorem sq_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (a * x) ^ 2 * Real.exp (-(a * x)) ≤ 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * x by positivity)
  nlinarith [mul_nonneg ha.le hx]

/- Lower bound of the distances to the integers for a frequency which is not well
approximated. -/
private theorem exists_dist_ge {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {α : ℝ} (hα : Irrational α)
    (hWA : ¬ WellApprox lam α) :
    ∃ c > 0, ∀ k : ℕ, k ≠ 0 → ∀ p : ℤ,
      c * Real.exp (-(2 / 3 * Real.log (1 / lam) * k)) ≤ |(k : ℝ) * α - p| := by
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  set Λ : ℝ := Real.log (1 / lam) with hΛdef
  have hlam : ∀ n : ℕ, lam ^ n = Real.exp (-(Λ * n)) := by
    intro n
    rw [hΛdef, one_div, Real.log_inv, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul,
      Real.exp_log h0]
  unfold WellApprox at hWA
  push Not at hWA
  obtain ⟨C, N, hCN⟩ := hWA
  obtain ⟨c₀, hc₀, hfin⟩ := exists_min_dist hα N
  set C' : ℝ := max C 1 with hC'
  have hC'0 : 0 < C' := lt_max_of_lt_right one_pos
  -- the constant
  set c₁ : ℝ := min 1 (Λ ^ 2 / (18 * C')) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 := min_le_left _ _
  set c : ℝ := min c₁ (min c₀ (2 / 3 * Λ)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun k hk p ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := by positivity
  have hexp1 : ∀ n : ℕ, Real.exp (-(2 / 3 * Λ * n)) ≤ 1 := fun n ↦ by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have hkd : |(k : ℝ) * α - p| = k * |α - p / k| := by
    rw [show (k : ℝ) * α - p = k * (α - p / k) by field_simp, abs_mul, abs_of_pos hkpos]
  by_cases hfar : 1 / (k : ℝ) ^ 2 ≤ |α - p / k|
  · -- far from the rational number
    have h2 : 1 / (k : ℝ) ≤ |(k : ℝ) * α - p| := by
      rw [hkd]
      calc 1 / (k : ℝ) = k * (1 / (k : ℝ) ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    refine le_trans ?_ h2
    rw [le_div_iff₀ hkpos]
    have h3 := mul_exp_neg_le (2 / 3 * Λ) k
    calc c * Real.exp (-(2 / 3 * Λ * k)) * k
        ≤ (2 / 3 * Λ) * Real.exp (-(2 / 3 * Λ * k)) * k := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 2 / 3 * Λ * k * Real.exp (-(2 / 3 * Λ * k)) := by ring
      _ ≤ 1 := h3
  · push Not at hfar
    -- reduction to lowest terms
    obtain ⟨g, p', q', hg, hcop, hp', hq'⟩ : ∃ (g : ℕ) (p' : ℤ) (q' : ℕ), 0 < g ∧
        IsCoprime p' (q' : ℤ) ∧ p = p' * g ∧ k = q' * g := by
      have hgpos : 0 < Int.gcd p k := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hk)
      obtain ⟨m, n, hmn, hm, hn⟩ := Int.exists_gcd_one hgpos
      have hn0 : 0 ≤ n := by
        by_contra hneg
        push Not at hneg
        have h3 : (n : ℤ) * (Int.gcd p k : ℤ) < 0 :=
          mul_neg_of_neg_of_pos hneg (by exact_mod_cast hgpos)
        omega
      refine ⟨Int.gcd p k, m, n.toNat, hgpos, ?_, hm, ?_⟩
      · rw [Int.toNat_of_nonneg hn0]
        exact Int.isCoprime_iff_gcd_eq_one.mpr hmn
      · have h3 : ((k : ℕ) : ℤ) = ((n.toNat * Int.gcd p k : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg hn0]
          exact hn
        exact_mod_cast h3
    have hq'0 : q' ≠ 0 := by rintro rfl; exact hk (by rw [hq', Nat.zero_mul])
    have hq'pos : (0 : ℝ) < q' := by positivity
    have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hkr : (k : ℝ) = q' * g := by exact_mod_cast hq'
    have hpr : (p : ℝ) = p' * g := by exact_mod_cast hp'
    have hfrac : (p : ℝ) / k = p' / q' := by rw [hkr, hpr]; field_simp
    have hred : |(k : ℝ) * α - p| = g * |(q' : ℝ) * α - p'| := by
      rw [hkr, hpr, show (q' : ℝ) * g * α - p' * g = g * (q' * α - p') by ring, abs_mul,
        abs_of_pos hgpos]
    have hge : |(q' : ℝ) * α - p'| ≤ |(k : ℝ) * α - p| := by
      rw [hred]; exact le_mul_of_one_le_left (abs_nonneg _) hg1
    have hqk : (q' : ℝ) ≤ k := by rw [hkr]; exact le_mul_of_one_le_right hq'pos.le hg1
    rcases lt_or_ge q' N with hlt | hge'
    · -- small denominators
      refine le_trans ?_ ((hfin q' hq'0 hlt p').trans hge)
      calc c * Real.exp (-(2 / 3 * Λ * k)) ≤ c₀ * 1 := by
            gcongr
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact hexp1 k
        _ = c₀ := mul_one _
    · -- large denominators
      rw [hfrac] at hfar
      have h2 := hCN p' q' hge' hq'0 hcop (hfar.trans_le (by gcongr))
      rw [hlam] at h2
      set d : ℝ := |(q' : ℝ) * α - p'| with hd
      have hdq : |α - p' / q'| = d / q' := by
        rw [hd, show (q' : ℝ) * α - p' = q' * (α - p' / q') by field_simp, abs_mul,
          abs_of_pos hq'pos]
        field_simp
      have h3 : Real.exp (-(Λ * ((5 * q' : ℕ) : ℝ))) ≤ C' * (q' : ℝ) ^ 2 * d ^ 8 := by
        refine h2.le.trans ?_
        rw [hdq]
        calc C * (q' : ℝ) ^ 10 * (d / q') ^ 8 = C * ((q' : ℝ) ^ 2 * d ^ 8) := by field_simp
          _ ≤ C' * ((q' : ℝ) ^ 2 * d ^ 8) := by gcongr; exact le_max_left _ _
          _ = _ := by ring
      have h4 := sq_mul_exp_neg_le (a := Λ / 3) (x := q') (by positivity) hq'pos.le
      set e : ℝ := Real.exp (-(2 / 3 * Λ * q')) with he
      have h5 : e ^ 8 = Real.exp (-(Λ * ((5 * q' : ℕ) : ℝ))) * Real.exp (-(Λ / 3 * q')) := by
        rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have h6 : (c₁ * e) ^ 8 ≤ d ^ 8 := by
        have h7 : c₁ ^ 8 ≤ c₁ := by
          calc c₁ ^ 8 ≤ c₁ ^ 1 := pow_le_pow_of_le_one hc₁0.le hc₁1 (by norm_num)
            _ = c₁ := pow_one _
        have h8 : (q' : ℝ) ^ 2 * Real.exp (-(Λ / 3 * q')) ≤ 18 / Λ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        calc (c₁ * e) ^ 8 = c₁ ^ 8 * e ^ 8 := mul_pow _ _ _
          _ ≤ (Λ ^ 2 / (18 * C')) *
              ((C' * (q' : ℝ) ^ 2 * d ^ 8) * Real.exp (-(Λ / 3 * q'))) := by
              rw [h5]
              gcongr
              exact h7.trans (min_le_right _ _)
          _ = (Λ ^ 2 / 18) * ((q' : ℝ) ^ 2 * Real.exp (-(Λ / 3 * q'))) * d ^ 8 := by field_simp
          _ ≤ (Λ ^ 2 / 18) * (18 / Λ ^ 2) * d ^ 8 := by gcongr
          _ = d ^ 8 := by field_simp
      have h7 : c₁ * e ≤ d :=
        (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).mp h6
      refine le_trans ?_ (h7.trans hge)
      refine mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        hc₁0.le
      gcongr

/- Lower bound of `|e ^ (2 π i x) - 1|` by the distance to the integers. -/
private theorem exists_int_norm_ex_sub_one_ge (x : ℝ) : ∃ p : ℤ, 4 * |x - p| ≤ ‖ex x - 1‖ := by
  refine ⟨round x, ?_⟩
  set y : ℝ := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have h1 : ex x = ex y := by
    have := ex_add_int y (round x)
    rwa [hy, sub_add_cancel] at this
  have h2 : ex y = Complex.exp (I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    rw [ex]; congr 1; push_cast; ring
  rw [h1, h2, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  have h3 : 2 / Real.pi * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have h4 : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases abs_cases y with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5]
      rw [h5] at h3
      refine abs_of_nonneg (le_trans ?_ h3)
      positivity
    · rw [h5, mul_neg, Real.sin_neg, abs_of_nonpos]
      rw [h5, mul_neg, Real.sin_neg] at h3
      have : 0 ≤ 2 / Real.pi * -(Real.pi * y) := by
        have : 0 ≤ -y := by linarith
        have h7 : -(Real.pi * y) = Real.pi * -y := by ring
        rw [h7]; positivity
      linarith
  rw [h4]
  have h5 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  linarith

/-- **Small divisors.** Let `0 < λ < 1` and let `α` be irrational and not well approximated in the
sense of `WellApprox`. There is a constant `c > 0` with
`c exp (-(2 / 3) log (1 / λ) |k|) ≤ ‖ex (k α) - 1‖` for every integer `k ≠ 0`. -/
theorem exists_small_divisor_ge {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {α : ℝ}
    (hα : Irrational α) (hWA : ¬ WellApprox lam α) :
    ∃ c > 0, ∀ k : ℤ, k ≠ 0 →
      c * Real.exp (-(2 / 3 * Real.log (1 / lam) * k.natAbs)) ≤ ‖ex (k * α) - 1‖ := by
  obtain ⟨c, hc, h⟩ := exists_dist_ge h0 h1 hα hWA
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_int_norm_ex_sub_one_ge (k * α)
  have hk' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have h2 : ∃ p' : ℤ, |(k : ℝ) * α - p| = |(k.natAbs : ℝ) * α - p'| := by
    rcases Int.natAbs_eq k with h3 | h3
    · exact ⟨p, by
        have h4 : (k : ℝ) = ((k.natAbs : ℤ) : ℝ) := congrArg (fun t : ℤ ↦ (t : ℝ)) h3
        rw [Int.cast_natCast] at h4
        rw [← h4]⟩
    · refine ⟨-p, ?_⟩
      have h4 : (k : ℝ) = ((-(k.natAbs : ℤ) : ℤ) : ℝ) := congrArg (fun t : ℤ ↦ (t : ℝ)) h3
      rw [Int.cast_neg, Int.cast_natCast] at h4
      have h5 : (k.natAbs : ℝ) = -(k : ℝ) := by linarith
      rw [h5, ← abs_neg]
      congr 1
      push_cast
      ring
  obtain ⟨p', hp'⟩ := h2
  have h3 := h k.natAbs hk' p'
  rw [← hp'] at h3
  linarith [abs_nonneg ((k : ℝ) * α - p)]

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
