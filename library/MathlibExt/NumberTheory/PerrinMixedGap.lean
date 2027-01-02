/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PerrinNegSquares
import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceRoots
import MathlibExt.NumberTheory.PerrinSquares
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The gap between indices in mixed Perrin square equations

For $R_{-k}^2 = R_h^r$ with $r = 1$ or $4$, the trace of the two large reciprocal
powers yields a quadratic in `xi ^ k`. Its two linear factors lie in a single extension
of degree at most twelve, where the separation bound for `xi` applies to both.
-/

namespace MetaMathlibExt.PerrinNegSq

open Polynomial IntermediateField NumberField

private theorem sa_ten : 4 < sa ^ 10 := by
  rw [show 10 = 2 * 5 by decide, sa_pow_even]
  exact lt_of_lt_of_le (by norm_num : (4 : ℝ) < (13247 / 10000) ^ 5)
    (pow_le_pow_left₀ (by norm_num) ra_gt.le _)

private noncomputable def mixedQuad (n k : ℕ) : ℂ :=
  (xi ^ k) ^ 2 + (2 - (ra : ℂ) ^ ((n : ℤ) - k)) * xi ^ k + 1

private theorem mixed_identity (n k : ℕ) :
    (ra : ℂ) ^ k * mixedQuad n k =
      xi ^ k * (((perrinNeg k : ℂ) - (ra : ℂ)⁻¹ ^ k) ^ 2 - (ra : ℂ) ^ n) := by
  have ha : (ra : ℂ) ≠ 0 := by exact_mod_cast ra_pos.ne'
  have he : (ra : ℂ) ^ ((n : ℤ) - k) = (ra : ℂ) ^ n / (ra : ℂ) ^ k := by
    rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast]
  have hb := rb_ne_zero
  have hc := rc_ne_zero
  have hp : xi * ((starRingEnd ℂ) dl) ^ 2 = ra := by
    rw [xi_def, conj_dl]
    field_simp
    linear_combination -prod_roots
  have hk : xi ^ k * (((starRingEnd ℂ) dl) ^ k) ^ 2 = (ra : ℂ) ^ k := by
    rw [← pow_mul, mul_comm k, pow_mul, ← mul_pow, hp]
  rw [mixedQuad, he, perrinNeg_sub, mul_pow, mul_sub (xi ^ k), ← mul_assoc, hk]
  field_simp
  ring

-- Clearing the denominator gives a polynomial over the rationals, so we may exchange
-- the real root with a nonreal root while keeping the integer Perrin value fixed.
private theorem mixed_ne_zero (n k : ℕ) (hk : 10 ≤ k) : mixedQuad n k ≠ 0 := by
  intro hz
  have he := mixed_identity n k
  rw [hz, mul_zero] at he
  have hu : xi ^ k ≠ 0 := by
    intro h
    have e := congrArg norm h
    simp [norm_xi] at e
  have hzero := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hu)
  let P : ℚ[X] := (C (perrinNeg k : ℚ) * X ^ k - 1) ^ 2 - X ^ (n + 2 * k)
  have hp (x : ℂ) (hx : x ≠ 0) :
      aeval x P = 0 ↔ ((perrinNeg k : ℂ) - x⁻¹ ^ k) ^ 2 = x ^ n := by
    simp only [P, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast,
      Rat.cast_intCast, map_one, sub_eq_zero, pow_add, pow_mul', inv_pow]
    field_simp
  have hb := (hp rb rb_ne_zero).mp (aeval_conj_eq_zero ((hp ra
    (by exact_mod_cast ra_pos.ne')).mpr hzero)).1
  rw [perrinNeg_eq, dl_def, add_right_comm, add_sub_cancel_right] at hb
  have hlarge : 1 < ‖(ra : ℂ)⁻¹ ^ k + ((starRingEnd ℂ) dl) ^ k‖ := by
    have h := norm_sub_le ((ra : ℂ)⁻¹ ^ k + ((starRingEnd ℂ) dl) ^ k) ((ra : ℂ)⁻¹ ^ k)
    rw [add_sub_cancel_left, norm_pow, norm_conj_dl, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ra_pos] at h
    linarith [ra_inv_pow_le_one k, sa_ten, pow_le_pow_right₀ one_lt_sa.le hk]
  rw [dl_def] at hlarge
  have h := congrArg norm hb
  rw [norm_pow, norm_pow, norm_rb] at h
  have hle : sa⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr sa_pos.le) (inv_le_one_of_one_le₀ one_lt_sa.le)
  nlinarith

private theorem mixed_root_height (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (ha : (ra : ℂ) ∈ F) (d : ℤ) {z : ℂ} (hz : z ∈ F)
    (he : z ^ 2 = ((ra : ℂ) ^ d - 2) * z - 1) :
    absLogHeight₁ (⟨z, hz⟩ : F) ≤ |(d : ℝ)| + 3 := by
  have : NumberField F := {}
  let a : F := ⟨ra, ha⟩
  let y : F := ⟨z, hz⟩
  have hc : a ^ 3 = a + 1 := by
    apply Subtype.ext
    have h := congrArg Complex.ofReal ra_cube
    push_cast at h
    simpa [a] using h
  have hq : y ^ 2 = (a ^ d - 2) * y - 1 := by
    apply F.val.injective
    rw [map_pow, map_sub, map_mul, map_sub, map_zpow₀, map_ofNat, map_one]
    exact he
  have hA : absLogHeight₁ a ≤ 1 :=
    (absLogHeight₁_le_of_cube hc).trans (log_root_bound_le.trans (by norm_num))
  have ht : absLogHeight₁ (a ^ d) ≤ |(d : ℝ)| := by
    rw [absLogHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hA
  have htwo := absLogHeight₁_add_le (1 : F) 1
  rw [one_add_one_eq_two, absLogHeight₁_one] at htwo
  have h := absLogHeight₁_sub_le ((a ^ d - 2) * y) 1
  rw [← hq, absLogHeight₁_pow, absLogHeight₁_one] at h
  change absLogHeight₁ y ≤ _
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
    absLogHeight₁_sub_le (a ^ d) 2, absLogHeight₁_mul_le (a ^ d - 2) y]

private theorem mixed_factor_bound {k : ℕ} (hk : 10 ^ 95 ≤ k) (d : ℤ)
    (hne : (xi ^ k) ^ 2 + (2 - (ra : ℂ) ^ d) * xi ^ k + 1 ≠ 0) :
    Real.exp (-(Real.sqrt k * (|(d : ℝ)| + 4) / 1000)) ^ 2 <
      ‖(xi ^ k) ^ 2 + (2 - (ra : ℂ) ^ d) * xi ^ k + 1‖ := by
  have hα : (ra : ℂ) ∈ K1 := by
    have h : (ra : ℂ) = (rb * rc)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← mul_assoc, prod_roots])
    rw [h]
    exact inv_mem (mul_mem rb_mem_K1 rc_mem_K1)
  let a := (ra : ℂ) ^ d - 2
  have ha : a ∈ K1 := sub_mem (zpow_mem hα d) (by norm_num)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4) (n := 2) (by decide)
  let z := (a + b) / 2
  let w := a - z
  have hz : z ^ 2 = a * z - 1 := by
    dsimp [z]
    linear_combination hb / 4
  have hw : w ^ 2 = a * w - 1 := by
    dsimp [w]
    linear_combination hz
  let p : K1[X] := X ^ 2 + (-C (⟨a, ha⟩ : K1) * X + 1)
  have hm : p.Monic := by
    unfold p
    apply monic_X_pow_add
    compute_degree!
  have hn : p.natDegree = 2 := by unfold p; compute_degree!
  have he : aeval z p = 0 := by
    simp only [p, map_add, map_mul, map_neg, map_pow, aeval_X, aeval_C, map_one,
      IntermediateField.algebraMap_apply]
    linear_combination hz
  let F := adjoinTop K1 z
  have : FiniteDimensional ℚ F := finiteDimensional_adjoinTop K1 z p hm he
  have hf : Module.finrank ℚ F ≤ 12 :=
    (finrank_adjoinTop_le K1 z p hm he).trans (by rw [hn]; have := finrank_K1; omega)
  have hK : K1 ≤ F := le_adjoinTop K1 z
  have hzf : z ∈ F := mem_adjoinTop K1 z
  have hwf : w ∈ F := sub_mem (hK ha) hzf
  have hprod : (xi ^ k * z - 1) * (xi ^ k * w - 1) =
      (xi ^ k) ^ 2 + (2 - (ra : ℂ) ^ d) * xi ^ k + 1 := by
    unfold w
    unfold a at hz ⊢
    linear_combination -(xi ^ k) ^ 2 * hz
  rw [← hprod] at hne ⊢
  have key (y : ℂ) (hy : y ∈ F) (hyq : y ^ 2 = a * y - 1) (hy0 : xi ^ k * y - 1 ≠ 0) :
      Real.exp (-(Real.sqrt k * (|(d : ℝ)| + 4) / 1000)) < ‖xi ^ k * y - 1‖ := by
    rw [show |(d : ℝ)| + 4 = |(d : ℝ)| + 3 + 1 by ring]
    exact perrin_separation F hK hf k hk y hy _ (mixed_root_height F (hK hα) d hy hyq) hy0
  rw [norm_mul, sq]
  exact mul_lt_mul_of_nonneg (key z hzf hz (left_ne_zero_of_mul hne))
    (key w hwf hw (right_ne_zero_of_mul hne)) (Real.exp_pos _).le (Real.exp_pos _).le

private theorem mixed_lower (n k : ℕ) (hk : 10 ^ 95 ≤ k)
    (hd : |(n : ℝ) - k| ≤ Real.sqrt k / 10) :
    Real.exp (-((k : ℝ) / 2) * Real.log sa) < ‖mixedQuad n k‖ := by
  have h := mixed_factor_bound hk ((n : ℤ) - k) (mixed_ne_zero n k (by omega))
  refine lt_trans ?_ h
  push_cast
  rw [sq, ← Real.exp_add]
  apply Real.exp_strictMono
  have hk' : (10 : ℝ) ^ 95 ≤ k := by exact_mod_cast hk
  have hs : 100 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
  have hp := Nat.cast_nonneg k (α := ℝ)
  nlinarith [Real.sq_sqrt hp, mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_left log_sa_ge' hp]

private theorem mixed_growth {n k : ℕ}
    (hsmall : sa ^ k * ‖xi ^ k + 1‖ ≤ 10 * sa ^ n) (hle : n ≤ k + 20)
    (hk : 10 ^ 95 ≤ k) : |(n : ℝ) - k| ≤ Real.sqrt k / 10 := by
  have hk' : (10 : ℝ) ^ 95 ≤ k := by exact_mod_cast hk
  have hs : 200 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
  have hle' : (n : ℝ) ≤ k + 20 := by exact_mod_cast hle
  rcases le_total (k : ℝ) n with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have hp := sa_pos
  have h1 := (mul_lt_mul_of_pos_left (I1 perrin_separation hk) (pow_pos hp k)).trans_le hsmall
  have h2 := Real.log_lt_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have h3 := gap_arith hk' (sub_nonneg.mpr h) (by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 12)])
  linarith

private theorem mixed_size {h k r : ℕ} (hr : r = 1 ∨ r = 4)
    (he : (perrinNeg k : ℝ) ^ 2 = (perrinSequence h : ℝ) ^ r)
    (herr : |(perrinSequence h : ℝ) - ra ^ h| ≤ 2) :
    r * h ≤ k + 20 ∧ sa ^ k * ‖xi ^ k + 1‖ ≤ 10 * sa ^ (r * h) := by
  have hp := sa_pos
  have ha := ra_pos
  have hs : (sa ^ (r * h)) ^ 2 = (ra ^ h) ^ r := by
    rw [← pow_mul', sa_pow_even, pow_mul']
  have he' : |(perrinNeg k : ℝ)| ^ 2 = (perrinSequence h : ℝ) ^ r := by
    rwa [sq_abs]
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  constructor
  · by_cases hh : h < 5
    · rcases hr with rfl | rfl <;> omega
    have h4 : 4 ≤ ra ^ h := by
      have h10 := sa_ten
      rw [show 10 = 2 * 5 by decide, sa_pow_even] at h10
      exact h10.le.trans (pow_le_pow_right₀ one_lt_ra.le (by omega))
    have hb : sa ^ (r * h) ≤ 4 * |(perrinNeg k : ℝ)| := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [hs, mul_pow, he']
      calc
        _ ≤ (2 * (perrinSequence h : ℝ)) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by rcases hr with rfl | rfl <;> norm_num)
            (by positivity)
    have h20 : 12 ≤ sa ^ 20 := by
      rw [show 20 = 10 * 2 by decide, pow_mul]
      nlinarith [sa_ten]
    apply (pow_le_pow_iff_right₀ one_lt_sa).mp
    rw [pow_add]
    exact le_trans (by linarith [abs_perrinNeg_le' k, one_le_sa_pow k] :
      sa ^ (r * h) ≤ sa ^ k * 12) (mul_le_mul_of_nonneg_left h20 (by positivity))
  · have hb : |(perrinNeg k : ℝ)| ≤ 9 * sa ^ (r * h) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [he', mul_pow, hs]
      calc
        _ ≤ (3 * ra ^ h) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ one_lt_ra.le (n := h)]) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by rcases hr with rfl | rfl <;> norm_num)
            (by positivity)
    linarith [abs_perrinNeg_ge' k, one_le_sa_pow (r * h)]

-- Use an integer exponent for the error. For the fourth power it is 5h and for
-- the first power it can be zero.
private theorem mixed_error {h k r : ℕ} (hr : r = 1 ∨ r = 4) (hle : r * h ≤ k + 20)
    (herr : |(perrinSequence h : ℝ) - ra ^ h| ≤ 2 * sa⁻¹ ^ h) :
    ∃ j : ℕ, 4 * j ≤ 5 * (k + 20) ∧
      |(perrinSequence h : ℝ) ^ r - ra ^ (r * h)| ≤ 80 * sa ^ j := by
  have hp := sa_pos
  have ha := ra_pos
  have hu : |(perrinSequence h : ℝ) - ra ^ h| ≤ 2 :=
    herr.trans (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_lt_sa.le)))
  rcases hr with rfl | rfl
  · refine ⟨0, by omega, ?_⟩
    rw [pow_one, one_mul, pow_zero]
    linarith
  refine ⟨5 * h, by omega, ?_⟩
  have hb : (perrinSequence h : ℝ) ≤ 3 * ra ^ h := by
    linarith [(abs_le.mp hu).2, one_le_pow₀ one_lt_ra.le (n := h)]
  have hs : (perrinSequence h : ℝ) ^ 2 ≤ (3 * ra ^ h) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb _
  rw [pow_mul' ra 4, show ∀ x y : ℝ, x ^ 4 - y ^ 4 =
    (x - y) * (x + y) * (x ^ 2 + y ^ 2) from fun x y => by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (perrinSequence h : ℝ) + ra ^ h),
    abs_of_nonneg (by positivity : 0 ≤ (perrinSequence h : ℝ) ^ 2 + (ra ^ h) ^ 2)]
  calc
    _ ≤ 2 * sa⁻¹ ^ h * (4 * ra ^ h) * (10 * (ra ^ h) ^ 2) := by
      gcongr <;> linarith
    _ = _ := by
      rw [← sa_pow_even, pow_mul', pow_mul' sa 5, inv_pow]
      field_simp
      ring

private theorem mixed_upper {h k r : ℕ} (hr : r = 1 ∨ r = 4) (hk : 10 ^ 95 ≤ k)
    (he : (perrinNeg k : ℝ) ^ 2 = (perrinSequence h : ℝ) ^ r)
    (hle : r * h ≤ k + 20)
    (herr : |(perrinSequence h : ℝ) - ra ^ h| ≤ 2 * sa⁻¹ ^ h) :
    ‖mixedQuad (r * h) k‖ < Real.exp (-((k : ℝ) / 2) * Real.log sa) := by
  have hp := sa_pos
  have ha := ra_pos
  have hh := congrArg norm (mixed_identity (r * h) k)
  have hc : ((perrinNeg k : ℂ) - (ra : ℂ)⁻¹ ^ k) ^ 2 - (ra : ℂ) ^ (r * h) =
      ((((perrinNeg k : ℝ) - ra⁻¹ ^ k) ^ 2 - ra ^ (r * h) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    norm_mul, norm_pow, norm_xi, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  have hrem : |((perrinNeg k : ℝ) - ra⁻¹ ^ k) ^ 2 - (perrinNeg k : ℝ) ^ 2| ≤ 7 := by
    rw [show ∀ x b : ℝ, (x - b) ^ 2 - x ^ 2 = b * (b - 2 * x) from fun x b => by ring,
      abs_mul, abs_of_pos (by positivity : 0 < ra⁻¹ ^ k)]
    calc
      _ ≤ ra⁻¹ ^ k * (ra⁻¹ ^ k + 2 * |(perrinNeg k : ℝ)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [abs_mul, abs_two, abs_of_pos (by positivity : 0 < ra⁻¹ ^ k)] using
          abs_sub (ra⁻¹ ^ k) (2 * (perrinNeg k : ℝ))
      _ ≤ ra⁻¹ ^ k * (7 * sa ^ k) :=
        mul_le_mul_of_nonneg_left (by
          linarith [ra_inv_pow_le_one k, abs_perrinNeg_le' k, one_le_sa_pow k]) (by positivity)
      _ ≤ 7 := by linarith [ra_inv_mul_sa_le k]
  obtain ⟨j, hj, hjb⟩ := mixed_error hr hle herr
  have hb : ra ^ k * ‖mixedQuad (r * h) k‖ ≤ 87 * sa ^ j := by
    rw [hh]
    refine le_trans (abs_sub_le _ ((perrinNeg k : ℝ) ^ 2) _) ?_
    rw [he] at hrem ⊢
    linarith [one_le_sa_pow j]
  apply lt_of_mul_lt_mul_left _ (pow_pos ha k).le
  apply lt_of_le_of_lt hb
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [← sa_pow_even, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  push_cast
  have hk' : (10 : ℝ) ^ 95 ≤ k := by exact_mod_cast hk
  have hj' : 4 * (j : ℝ) ≤ 5 * (k + 20 : ℝ) := by exact_mod_cast hj
  have hd : 1000 ≤ 3 * (k : ℝ) / 2 - j := by linarith
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 87),
    mul_le_mul_of_nonneg_right hd (Real.log_pos one_lt_sa).le, log_sa_ge']

-- For an odd q, -1 and 1 remain two units apart after taking qth powers.
-- The certified approximation at q1 bounds both parts of this distance.
set_option exponentiation.threshold 2000 in
private theorem mixed_short {n k : ℕ} (hk : k < 10 ^ 95)
    (hsmall : sa ^ k * ‖xi ^ k + 1‖ ≤ 10 * sa ^ n) : k < n + 1640 := by
  by_contra! h
  have hp := sa_pos
  have ha : 10 * (q1 : ℝ) < sa ^ 1640 := by
    rw [show 1640 = 2 * 820 by decide, sa_pow_even]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13247 / 10000) ra_gt.le _)
    unfold q1
    norm_num
  have hb : (q1 : ℝ) * ‖xi ^ k + 1‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (pow_pos hp k).le
    rw [mul_one, mul_left_comm]
    calc
      _ ≤ (q1 : ℝ) * (10 * sa ^ n) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = sa ^ n * (10 * (q1 : ℝ)) := by ring
      _ < sa ^ n * sa ^ 1640 := mul_lt_mul_of_pos_left ha (pow_pos hp _)
      _ ≤ sa ^ k := by rw [← pow_add]; exact pow_le_pow_right₀ one_lt_sa.le h
  have hc : (k : ℝ) * ‖xi ^ q1 - 1‖ < 1 := by
    have hkr : (k : ℝ) < 10 ^ 95 := by exact_mod_cast hk
    apply lt_of_le_of_lt (mul_le_mul hkr.le xi_q1 (norm_nonneg _) (by positivity))
    unfold scale
    norm_num
  have h1 := MathlibExt.Combinatorics.PrimeWalk.unit_pow_bound
    (show ‖(-1 : ℂ)‖ = 1 by simp) (show ‖xi ^ k‖ = 1 by simp [norm_xi]) q1
  have h2 := MathlibExt.Combinatorics.PrimeWalk.unit_pow_bound
    (show ‖xi ^ q1‖ = 1 by simp [norm_xi]) norm_one k
  rw [show (-1 : ℂ) - xi ^ k = -(xi ^ k + 1) by ring, norm_neg] at h1
  rw [one_pow, ← pow_mul, mul_comm q1, pow_mul] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((-1 : ℂ) ^ q1) ((xi ^ k) ^ q1) 1
  rw [norm_neg_one_pow_odd_sub_one q1_odd] at h3
  linarith

/-- For natural $h,k$ and $r$ equal to 1 or 4, if the square of the Perrin term at $-k$
equals the $r$th power of the Perrin term at $h$, then $k<10^{95}$ and
$|rh-k|<1640$. -/
public theorem mixed_gap {h k r : ℕ} (hr : r = 1 ∨ r = 4)
    (he : perrinNeg k ^ 2 = (perrinSequence h : ℤ) ^ r) :
    k < 10 ^ 95 ∧ |((r * h : ℕ) : ℤ) - k| < 1640 := by
  have he' : (perrinNeg k : ℝ) ^ 2 = (perrinSequence h : ℝ) ^ r := by exact_mod_cast he
  have herr := perrin_error sum_roots pair_roots prod_roots (norm_rb.trans norm_rc.symm) h
  rw [norm_rb] at herr
  have hu : |(perrinSequence h : ℝ) - ra ^ h| ≤ 2 :=
    herr.trans (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (inv_nonneg.mpr sa_pos.le) (inv_le_one_of_one_le₀ one_lt_sa.le)))
  obtain ⟨hle, hsmall⟩ := mixed_size hr he' hu
  have hk : k < 10 ^ 95 := by
    by_contra! hk
    exact (mixed_lower _ k hk (mixed_growth hsmall hle hk)).not_ge
      (mixed_upper hr hk he' hle herr).le
  have := mixed_short hk hsmall
  exact ⟨hk, by rw [abs_lt]; omega⟩

end MetaMathlibExt.PerrinNegSq
