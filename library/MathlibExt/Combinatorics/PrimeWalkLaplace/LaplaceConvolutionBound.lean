/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceBilinear
import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceProduct
import Mathlib.Tactic

/-!
# Passing from finite rectangles to a twisted Dirichlet series

For sufficiently large `X` and `s ≥ 1 + step X`, the second moment estimate gives
absolute convergence for the controlled factors. We can then take the limit of finite
square sums in the formula for the weighted convolution.
-/

open Finset Filter
open scoped LSeries.notation

namespace MathlibExt.Combinatorics.PrimeWalk

/-- A real coefficient weighted by the reciprocal power and twisted by `z^n`. -/
@[expose] public noncomputable def twistTerm (s : ℝ) (z : ℂ) (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  (rho s n : ℂ) * a n * z ^ n

variable {s X : ℝ} {z : ℂ} {a : ℕ → ℝ}

private lemma controlled_series :
    ∀ᶠ X : ℝ in atTop, ∀ {s : ℝ}, 1 + step X ≤ s →
      ∀ {a}, Controlled a → LSeriesSummable (fun n => (a n : ℂ)) s := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), rho_sum_bound, energy_bound] with X hx hr he
  intro s hs a ha
  have hp : 0 < s := by linarith [step_pos hx]
  apply summable_norm_iff.mp
  apply summable_of_sum_le (c := 2 * X ^ 16 + X ^ 80) (fun _ => norm_nonneg _)
  intro S
  refine le_trans ?_ (add_le_add (hr hs S) (he hs ha S))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [← weight_term hp 0]
  change ‖(↑(weight s 0 0 n) : ℂ) * a n‖ ≤ _
  rw [show weight s 0 0 n = rho s n by simp [rho, weight], norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg ..)]
  conv_rhs => lhs; rw [← mul_one (rho s n)]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (rho_nonneg ..)
  nlinarith [sq_nonneg (|a n| - 1), sq_abs (a n)]

private lemma twist_series (hz : ‖z‖ = 1) (hs : 0 < s)
    (ha : LSeriesSummable (fun n => (a n : ℂ)) s) : Summable (twistTerm s z a) := by
  refine ha.norm.of_norm_bounded fun n => ?_
  rw [← weight_term hs 0, show weight s 0 0 n = rho s n by simp [weight, rho], twistTerm,
    norm_mul, norm_pow, hz, one_pow, mul_one]

/-- For sufficiently large scales, controlled coefficients at `s ≥ 1 + step X` twisted
by any unit complex phase give a summable sequence. -/
public lemma summable_controlled :
    ∀ᶠ X : ℝ in atTop, ∀ {s : ℝ}, 1 + step X ≤ s →
      ∀ {a}, Controlled a → ∀ {z : ℂ}, ‖z‖ = 1 → Summable (twistTerm s z a) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), controlled_series] with X hx h
  intro s hs a ha z hz
  exact twist_series hz (by linarith [step_pos hx]) (h hs ha)

private lemma tendsto_squares :
    Tendsto (fun n : ℕ => range n ×ˢ range n) atTop atTop := by
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_ge_atTop (S.sup (fun p : ℕ × ℕ => p.1 + p.2 + 1))] with n hn
  intro p hp
  have h := (le_sup (f := fun p : ℕ × ℕ => p.1 + p.2 + 1) hp).trans hn
  exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩


/-- For large scales and `s ≥ 1 + step X`, take two real arithmetic functions with
controlled coefficients. For a unit complex phase, a common norm bound on all finite
square sums bounds the norm of the twisted sum for their Dirichlet convolution.
The terms of this last sum are summable. -/
public theorem convolution_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {s : ℝ}, 1 + step X ≤ s →
      ∀ {z : ℂ}, ‖z‖ = 1 → ∀ {a b : ArithmeticFunction ℝ}, Controlled a → Controlled b →
      ∀ {B : ℝ}, (∀ N, ‖bilinear s z a b (range N) (range N)‖ ≤ B) →
        Summable (twistTerm s z (a * b : ArithmeticFunction ℝ)) ∧
          ‖∑' n, twistTerm s z (a * b : ArithmeticFunction ℝ) n‖ ≤ B := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), controlled_series] with X hx h
  intro s hs z hz a b ha hb B hB
  have hp : 0 < s := by linarith [step_pos hx]
  have he : ((fun n => (a n : ℂ)) ⍟ (fun n => (b n : ℂ))) =
      fun n => ((a * b) n : ℂ) := by
    ext n
    simp only [LSeries.convolution_def, ArithmeticFunction.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have ha' := h hs ha
  have hb' := h hs hb
  constructor
  · apply twist_series hz hp
    rw [← he]
    exact ha'.convolution hb'
  have ht := weighted_convolution ha' hb' (fun n => z ^ n)
    (fun n => by rw [norm_pow, hz, one_pow])
  rw [he] at ht
  have hw (f : ℕ → ℂ) (n : ℕ) : LSeries.term f s n = (rho s n : ℂ) * f n := by
    rw [← weight_term hp 0]
    simp [weight, rho]
  simp only [hw] at ht
  have hsum : (∑' n, twistTerm s z (a * b : ArithmeticFunction ℝ) n) =
      ∑' n, z ^ n * ((rho s n : ℂ) * (a * b) n) :=
    tsum_congr fun n => mul_comm _ _
  rw [hsum]
  apply le_of_tendsto (ht.comp tendsto_squares).norm
  filter_upwards with N
  refine le_trans (le_of_eq (congrArg norm ?_)) (hB N)
  rw [Function.comp_apply, sum_product, bilinear]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  exact sum_congr rfl fun n _ => by
    simp only [← pow_mul, Nat.mul_comm m n]
    ring

end MathlibExt.Combinatorics.PrimeWalk
