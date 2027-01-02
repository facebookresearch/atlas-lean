/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceConvolutionBound
import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceLinear
import Mathlib.Tactic

/-!
# A twisted von Mangoldt series on the minor arcs

Truncating the Möbius and von Mangoldt functions at the splitting parameter gives a
short sum, two products with a constant or logarithmic factor, and a product with both
factors vanishing up to that parameter. This decomposition in the ring of arithmetic
functions keeps the interval restrictions in the bilinear estimates independent.
-/

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

private def initial (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

private lemma initial_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    initial U f n = if n ≤ U then f n else 0 := rfl

private lemma initial_support (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ)
    (hn : initial U f n ≠ 0) : n ≤ U := by
  by_contra h
  simp [initial_apply, h] at hn

private lemma product_support (U : ℕ) (f g : ArithmeticFunction ℝ) (n : ℕ)
    (hn : (initial U f * initial U g) n ≠ 0) : n ≤ U * U := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨d,e⟩, hd, hde⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h : d * e = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← h]
  exact Nat.mul_le_mul (initial_support U f d (left_ne_zero_of_mul hde))
    (initial_support U g e (right_ne_zero_of_mul hde))

private lemma controlled_small (f : ArithmeticFunction ℝ) (hf : ∀ n, |f n| ≤ 1) :
    Controlled f := by
  intro n
  left
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact (hf n).trans (by exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)

private lemma moebius_bound (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast abs_moebius_le_one (n := n)

private lemma mangoldt_bound (U n : ℕ) : |initial U Λ n| ≤ Λ n := by
  rw [initial_apply]
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  rw [abs_zero]
  exact vonMangoldt_nonneg

private lemma moebius_initial (U n : ℕ) : |initial U μ n| ≤ 1 := by
  rw [initial_apply]
  split
  · exact moebius_bound n
  norm_num

private lemma controlled_product (U : ℕ) :
    Controlled (initial U μ * initial U Λ : ArithmeticFunction ℝ) := by
  intro n
  right
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j =>
    initial U μ i * initial U Λ j), ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (moebius_initial U _)).trans
    (mangoldt_bound ..)

private lemma remainder (U : ℕ) :
    Controlled (((μ : ArithmeticFunction ℝ) - initial U μ) * ζ : ArithmeticFunction ℝ) ∧
      ∀ n ≤ U, (((μ : ArithmeticFunction ℝ) - initial U μ) * ζ) n = 0 := by
  constructor
  · intro n
    left
    rw [coe_mul_zeta_apply]
    refine (abs_sum_le_sum_abs ..).trans ?_
    apply le_trans (b := ∑ _d ∈ n.divisors, (1 : ℝ))
    · apply sum_le_sum
      intro d _
      rw [sub_apply, initial_apply]
      split
      · simp
      rw [sub_zero]
      exact moebius_bound _
    simp
  intro n hn
  rw [coe_mul_zeta_apply]
  exact sum_eq_zero fun d hd => by
    rw [sub_apply, initial_apply, ite_eq_left ((Nat.divisor_le hd).trans hn), sub_self]

private lemma decomposition (U : ℕ) :
    Λ = initial U μ * log + initial U Λ - (initial U μ * initial U Λ) * ζ +
      (((μ : ArithmeticFunction ℝ) - initial U μ) * ζ) * (Λ - initial U Λ) := by
  rw [sub_mul, coe_moebius_mul_coe_zeta, ← vonMangoldt_mul_zeta]
  ring


private lemma combine {s X : ℝ} {z : ℂ} {a b c d : ArithmeticFunction ℝ}
    (hx : 2 ≤ X) (h : Λ = a + b - c + d)
    (ha : Summable (twistTerm s z a) ∧ ‖∑' n, twistTerm s z a n‖ ≤ X ^ 8 + 1)
    (hb : Summable (twistTerm s z b) ∧ ‖∑' n, twistTerm s z b n‖ ≤ X ^ 4)
    (hc : Summable (twistTerm s z c) ∧ ‖∑' n, twistTerm s z c n‖ ≤ X ^ 8 + 1)
    (hd : Summable (twistTerm s z d) ∧ ‖∑' n, twistTerm s z d n‖ ≤ X ^ 8 + 2) :
    ‖∑' n, twistTerm s z Λ n‖ ≤ 8 * X ^ 8 := by
  have he (n) : twistTerm s z Λ n = twistTerm s z a n + twistTerm s z b n -
      twistTerm s z c n + twistTerm s z d n := by
    simp only [h, twistTerm, add_apply, sub_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  simp_rw [he]
  rw [((ha.1.add hb.1).sub hc.1).tsum_add hd.1, (ha.1.add hb.1).tsum_sub hc.1,
    ha.1.tsum_add hb.1]
  refine (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add ha.2 hb.2)) hc.2)) hd.2).trans ?_)
  have h1 : 1 ≤ X := by linarith
  linarith [pow_le_pow_right₀ h1 (show 4 ≤ 8 by decide), one_le_pow₀ (n := 8) h1]

/-- For all sufficiently large `X`, a unit complex phase on the minor arcs and a real
exponent `s ≥ 1 + step X` give a twisted von Mangoldt series of norm at most `8 X^8`. -/
public theorem minor_series :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z →
      ∀ {s : ℝ}, 1 + step X ≤ s → ‖∑' n, twistTerm s z Λ n‖ ≤ 8 * X ^ 8 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), convolution_bound, summable_controlled,
    short_linear, typeI_bound, typeII_bound] with X hx hc hs' hl hi hii
  intro z hz hm s hs
  let U := splitAtScale X
  have hp : 0 < X := by linarith
  have h1 := (le_add_of_nonneg_right (step_pos hp).le).trans hs
  have hu : (U : ℝ) ≤ X ^ 512 :=
    (split_bounds hx).2.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hu' (f : ArithmeticFunction ℝ) (n : ℕ) (hn : initial U f n ≠ 0) :
      (n : ℝ) ≤ X ^ 512 :=
    (show (n : ℝ) ≤ U by exact_mod_cast initial_support U f n hn).trans hu
  have hcμ := controlled_small _ (moebius_initial U)
  have hcl : Controlled log := fun n => Or.inr (abs_of_nonneg (Real.log_natCast_nonneg n)).le
  apply combine hx (decomposition U)
  · apply hc hs hz hcμ hcl
    exact fun N => hi hz hm h1 hcμ hcl (hu' μ) 1 le_rfl (fun _ _ => (pow_one _).symm) N N
  · have hb : Controlled (initial U Λ) := fun n =>
      Or.inr ((mangoldt_bound U n).trans vonMangoldt_le_log)
    have ht := hs' hs hb hz
    refine ⟨ht, le_of_tendsto ht.hasSum.tendsto_sum_nat.norm ?_⟩
    exact Eventually.of_forall (hl hz h1 hb (hu' Λ))
  · have ht (n) (hn : (initial U μ * initial U Λ) n ≠ 0) : (n : ℝ) ≤ X ^ 512 := by
      have hn' := product_support U μ Λ n hn
      calc
        _ ≤ (U : ℝ) * U := by exact_mod_cast hn'
        _ ≤ X ^ 256 * X ^ 256 := mul_self_le_mul_self (by positivity) (split_bounds hx).2
        _ = _ := by rw [← pow_add]
    have hcz : Controlled (ζ : ArithmeticFunction ℝ) := by
      apply controlled_small
      intro n
      rw [natCoe_apply, zeta_apply]
      split <;> norm_num
    have hze (n : ℕ) (hn : 0 < n) : (ζ : ArithmeticFunction ℝ) n = Real.log n ^ 0 := by
      rw [natCoe_apply, zeta_apply_ne hn.ne', Nat.cast_one, pow_zero]
    apply hc hs hz (controlled_product U) hcz
    exact fun N => hi hz hm h1 (controlled_product U) hcz ht 0 (by decide) hze N N
  have hct : Controlled (Λ - initial U Λ : ArithmeticFunction ℝ) := by
    intro n
    right
    rw [sub_apply, initial_apply]
    split
    · rw [sub_self, abs_zero]
      exact Real.log_natCast_nonneg n
    rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log
  obtain ⟨hr, hr'⟩ := remainder U
  apply hc hs hz hr hct
  intro N
  apply hii hz hm hs hr hct hr' _ N N
  exact fun n hn => by rw [sub_apply, initial_apply, ite_eq_left hn, sub_self]

/-- The mass of order 200 twisted by a complex frequency. -/
@[expose] public def twist (X : ℝ) (z : ℂ) : ℂ :=
  ∑' n, (mass X 200 n : ℂ) * z ^ n

private lemma phase_moment {X : ℝ} {z : ℂ} (hx : 0 < X) (hz : ‖z‖ = 1)
    (hm : ∀ {s : ℝ}, 1 + step X ≤ s → ‖∑' n, twistTerm s z Λ n‖ ≤ 8 * X ^ 8)
    (j : ℕ) {s : ℝ} (hs : 1 + step X ≤ s) :
    ‖moment (fun n => (Λ n : ℂ) * z ^ n) s (step X) j‖ ≤ 2 ^ j * (8 * X ^ 8) := by
  have hh := step_pos hx
  induction j generalizing s with
  | zero =>
    have he (n) : (weight s (step X) 0 n : ℂ) * ((Λ n : ℂ) * z ^ n) =
        twistTerm s z Λ n := by simp [weight, rho, twistTerm, mul_assoc]
    simp only [moment, he, pow_zero, one_mul]
    exact hm hs
  | succ j ih =>
    have hp : 0 < s := by linarith
    have hf : LSeriesSummable (fun n => (Λ n : ℂ) * z ^ n) s := by
      have ht : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
        LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; linarith)
      refine ht.norm.of_norm_bounded fun n => ?_
      rw [← weight_term hp 0, ← weight_term hp 0, ← mul_assoc, norm_mul, norm_pow, hz,
        one_pow, mul_one]
    rw [moment_succ hp hh.le j hf, pow_succ', mul_assoc, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (ih hs) (ih (by linarith)))

/-- At all sufficiently large scales, the mass of order 200 twisted by a unit complex
number satisfying the minor arc condition sums to a number of norm at most `1/X`. -/
public theorem minor_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z → ‖twist X z‖ ≤ X⁻¹ := by
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 200 * 8), minor_series] with X hx hm
  intro z hz h
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have he : twist X z = (step X : ℂ) *
      moment (fun n => (Λ n : ℂ) * z ^ n) (1 + step X) (step X) 200 := by
    simp only [twist, mass, moment, Complex.ofReal_mul, mul_assoc, tsum_mul_left]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (step_pos hp)]
  refine (mul_le_mul_of_nonneg_left (phase_moment hp hz (hm hz h) 200 le_rfl)
    (step_pos hp).le).trans ?_
  rw [step, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hp,
    ← mul_assoc (2 ^ 200 : ℝ), mul_assoc, ← pow_succ]
  have h1 : 1 ≤ X := by norm_num at hx; linarith
  apply le_trans (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1 (by decide)

end
end MathlibExt.Combinatorics.PrimeWalk
