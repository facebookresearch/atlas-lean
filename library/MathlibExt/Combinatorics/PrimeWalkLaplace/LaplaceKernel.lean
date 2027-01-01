/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplacePeriodicTail
import Mathlib.Tactic

/-!
# Cancellation beyond an exponential cutoff

For unit complex numbers at distance at least `exp(-X)/2` from one, summation by parts
bounds geometric sums with decreasing weights. For large `X`, starting at `⌈exp(4X)⌉`
gives a uniform power saving for the weights `1/n^s` and `(log n)/n^s` with `s ≥ 1`.
-/

open Filter Finset Real

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

/-- The reciprocal power of the natural index at a real exponent. -/
@[expose] public def rho (s : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ) ^ s

/-- The first index in the long interval at scale `X`. -/
@[expose] public def cutoff (X : ℝ) : ℕ := ⌈exp (4 * X)⌉₊

/-- The minor arc condition requires distance at least `exp(-X)` from one at every positive
integer exponent at most `X^512`. -/
@[expose] public def Minor (X : ℝ) (z : ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X ^ 512 → exp (-X) ≤ ‖z ^ d - 1‖

variable {s X : ℝ} {z : ℂ}

/-- The reciprocal power is nonnegative, including at the zero index. -/
public lemma rho_nonneg (s : ℝ) (n : ℕ) : 0 ≤ rho s n := by unfold rho; positivity

/-- At exponents at least one, the reciprocal power is bounded by the reciprocal. -/
public lemma rho_le_inv (hs : 1 ≤ s) (n : ℕ) : rho s n ≤ (n : ℝ)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rho, Real.zero_rpow (by linarith : s ≠ 0)]
  rw [rho, one_div]
  apply inv_anti₀ (by positivity)
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs

/-- For `X ≥ 1`, the logarithm of the cutoff is at most `5X`. -/
public lemma log_cutoff_le (hx : 1 ≤ X) : log (cutoff X) ≤ 5 * X := by
  have he : exp (4 * X) ≤ (cutoff X : ℝ) := Nat.le_ceil _
  have hp := exp_pos (4 * X)
  rw [Real.log_le_iff_le_exp (hp.trans_le he), show 5 * X = 4 * X + X by ring, exp_add]
  have hu : (cutoff X : ℝ) < exp (4 * X) + 1 := Nat.ceil_lt_add_one hp.le
  nlinarith [add_one_le_exp X, one_le_exp (show 0 ≤ 4 * X by linarith)]

private lemma geom_bound (hz : ‖z‖ = 1) (ha : exp (-X) / 2 ≤ ‖z - 1‖) (a b : ℕ) :
    ‖∑ i ∈ range b, z ^ (a + i)‖ ≤ 4 * exp X := by
  have hp : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) ha
  simp_rw [pow_add, ← mul_sum]
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, geom_sum_eq (sub_ne_zero.mp
    (norm_pos_iff.mp hp)), norm_div, div_le_iff₀ hp]
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow, hz, one_pow, norm_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * exp X))
  rw [exp_neg]
  field_simp
  norm_num

private lemma by_parts (hz : ‖z‖ = 1) (ha : exp (-X) / 2 ≤ ‖z - 1‖)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hd : Antitone w) (a b : ℕ) :
    ‖∑ i ∈ range b, w i • z ^ (a + i)‖ ≤ w 0 * (4 * exp X) := by
  cases b with
  | zero => simpa using mul_nonneg (hw 0) (by positivity : 0 ≤ 4 * exp X)
  | succ b =>
    rw [sum_range_by_parts]
    refine (norm_sub_le ..).trans ?_
    calc
      _ ≤ w b * (4 * exp X) + ∑ i ∈ range b, (w i - w (i + 1)) * (4 * exp X) := by
        apply add_le_add
        · rw [Nat.add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw b)]
          exact mul_le_mul_of_nonneg_left (geom_bound hz ha _ _) (hw b)
        · apply norm_sum_le_of_le
          intro i _
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
            (hd (Nat.le_succ i)))]
          exact mul_le_mul_of_nonneg_left (geom_bound hz ha _ _) (sub_nonneg.mpr
            (hd (Nat.le_succ i)))
      _ = _ := by rw [← sum_mul, sum_range_sub']; ring


/-- For sufficiently large `X`, a unit complex number at distance at least `exp(-X)/2`
from one gives a geometric sum of norm at most `1/X^400` on any interval starting at
the cutoff, weighted by `(log n)^k / n^s` with `k ≤ 1` and `s ≥ 1`. -/
public theorem long_kernel :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → exp (-X) / 2 ≤ ‖z - 1‖ →
      ∀ {s : ℝ}, 1 ≤ s → ∀ k : ℕ, k ≤ 1 → ∀ b : ℕ,
        ‖∑ n ∈ Ico (cutoff X) b, (rho s n : ℂ) * (log n : ℂ) ^ k * z ^ n‖ ≤
          (X ^ 400)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.isLittleO_pow_exp_atTop (n := 401)).bound (by norm_num : (0 : ℝ) < 1 / 20)]
    with X hx hb
  intro z hz ha s hs k hk b
  have hp : 0 < X := by linarith
  have he : exp (4 * X) ≤ (cutoff X : ℝ) := Nat.le_ceil _
  have he' : exp k ≤ (cutoff X : ℝ) :=
    (Real.exp_le_exp.mpr (by have : (k : ℝ) ≤ 1 := (by exact_mod_cast hk); linarith)).trans he
  let w (i : ℕ) := log (cutoff X + i : ℕ) ^ k / ((cutoff X + i : ℕ) : ℝ) ^ s
  have hw (i : ℕ) : 0 ≤ w i :=
    div_nonneg (pow_nonneg (log_natCast_nonneg _) _) (by positivity)
  have hd : Antitone w := fun i j hij =>
    log_weight_antitone hs k (he'.trans (by exact_mod_cast Nat.le_add_right _ i)) (by omega)
  rw [sum_Ico_eq_sum_range]
  have eq (i : ℕ) : (rho s (cutoff X + i) : ℂ) * (log (cutoff X + i : ℕ) : ℂ) ^ k *
      z ^ (cutoff X + i) = w i • z ^ (cutoff X + i) := by
    simp [w, rho, Complex.real_smul, div_eq_mul_inv, mul_comm]
  simp_rw [eq]
  refine (by_parts hz ha w hw hd _ _).trans ?_
  have hl : log (cutoff X) ^ k ≤ 5 * X := by
    interval_cases k
    · rw [pow_zero]; linarith
    simpa using log_cutoff_le hx
  have h0 : w 0 ≤ 5 * X / exp (4 * X) := by
    simp only [w, Nat.add_zero]
    exact div_le_div₀ (by positivity) hl (exp_pos _)
      (he.trans (Real.self_le_rpow_of_one_le ((one_le_exp (by positivity)).trans he) hs))
  refine (mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 4 * exp X)).trans ?_
  simp only [Real.norm_eq_abs, abs_of_pos hp, abs_pow, abs_of_pos (exp_pos _)] at hb
  have hl' : 20 * X ^ 401 ≤ exp X := by linarith
  rw [← one_div (X ^ 400), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  calc
    _ = 20 * X ^ 401 * exp X := by ring
    _ ≤ exp X * exp X := by gcongr
    _ ≤ exp (4 * X) := by rw [← exp_add, exp_le_exp]; linarith

end
end MathlibExt.Combinatorics.PrimeWalk
