/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
public import MathlibExt.Combinatorics.Additive.DenseModel
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import Mathlib.Tactic

/-!
# Bounding the two-variable arithmetic cut norm

For a real function on a finite abelian group with decidable equality, any nonnegative bound
for the norms of its normalized Fourier coefficients bounds its parameter-one arithmetic cut
norm. Apply Fourier inversion in the sum of the two variables and Plancherel to each test
indicator.
-/

open Finset
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
open MathlibExt.Combinatorics.Additive.DenseModel

namespace MathlibExt.NumberTheory.PrimeClosure

variable {G : Type*} [AddCommGroup G] [Fintype G]

private noncomputable def coeff (f : G → ℝ) := dftFun (fun x => (f x : ℂ))

/-- For a real function bounded by one in absolute value on a finite abelian
group, apply `sum_norm_sq_dftFun` to its complex lift to bound the unnormalized
Fourier energy by the square of the group order. -/
private theorem pl (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ ψ, ‖coeff f ψ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 := by
  unfold coeff
  rw [sum_norm_sq_dftFun, sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (x : G) (_ : x ∈ univ) : ‖(f x : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  simpa using sum_le_sum he

private theorem invert (f g h : G → ℝ) :
    ((∑ x : G, ∑ y : G, f (x + y) * (g x * h y) : ℝ) : ℂ) =
    (Fintype.card G : ℂ)⁻¹ * ∑ ψ, coeff f ψ * star (coeff g ψ * coeff h ψ) := by
  push_cast
  have he (x y : G) := dft_inversion (fun z => (f z : ℂ)) (x + y)
  simp_rw [he, mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [show (∑ x : G, ∑ y : G, ∑ ψ : AddChar G ℂ,
      star (ψ (x + y)) * dftFun (fun z => (f z : ℂ)) ψ * (g x * (h y : ℂ))) =
    ∑ ψ, ∑ x, ∑ y, star (ψ (x + y)) * coeff f ψ * (g x * (h y : ℂ)) by
      simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset (AddChar G ℂ)))]
      rfl]
  refine sum_congr rfl fun ψ _ => ?_
  simp only [coeff, dftFun, star_mul, star_sum, Complex.star_def,
    Complex.conj_ofReal, AddChar.map_add_eq_mul]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem pair_bound (f g h : G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ ψ, ‖coeff f ψ‖ ≤ c * Fintype.card G)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) :
    |∑ x : G, ∑ y : G, f (x + y) * (g x * h y)| ≤ c * (Fintype.card G : ℝ) ^ 2 := by
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : ∑ ψ, ‖coeff g ψ‖ * ‖coeff h ψ‖ ≤ (Fintype.card G : ℝ) ^ 2 := by
    have ht := sum_le_sum (s := (univ : Finset (AddChar G ℂ))) (fun ψ _ =>
      show 2 * (‖coeff g ψ‖ * ‖coeff h ψ‖) ≤ ‖coeff g ψ‖ ^ 2 + ‖coeff h ψ‖ ^ 2 by
        nlinarith [sq_nonneg (‖coeff g ψ‖ - ‖coeff h ψ‖)])
    rw [← mul_sum, sum_add_distrib] at ht
    linarith [pl g hg, pl h hh]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, invert, norm_mul,
    norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, norm_star]
  calc
    _ ≤ ∑ ψ, c * Fintype.card G * (‖coeff g ψ‖ * ‖coeff h ψ‖) := by
      exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hf _) (by positivity)
    _ ≤ c * Fintype.card G * (Fintype.card G : ℝ) ^ 2 := by rw [← mul_sum]; gcongr
    _ = _ := by ring

/-- For a finite abelian group with decidable equality, a nonnegative
upper bound `c` on the norms of all normalized Fourier coefficients of
a real function also bounds its arithmetic cut norm at parameter one. -/
public theorem cut_of_fourier [DecidableEq G] (f : G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ ψ : AddChar G ℂ,
      ‖dftFun (fun x => (f x : ℂ)) ψ‖ ≤ c * Fintype.card G) :
    arithCutNorm 1 f ≤ c := by
  refine (arithCutNorm_le_iff _ _).mpr fun A => ?_
  let g (x : G) := if (fun _ : Fin 1 => x) ∈ A 1 then (1 : ℝ) else 0
  let h (y : G) := if (fun _ : Fin 1 => y) ∈ A 0 then (1 : ℝ) else 0
  have ht := pair_bound f g h hc hf (by intro x; unfold g; split <;> simp)
    (by intro y; unfold h; split <;> simp)
  rw [Fintype.expect_equiv (finTwoArrowEquiv G) _ (fun z => f (z.1 + z.2) * (g z.1 * h z.2)),
    Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card G * (Fintype.card G : ℝ)),
    div_le_iff₀ (by positivity)]
  · rwa [sq] at ht
  intro x
  have h₁ : x ∘ (0 : Fin 2).succAbove = fun _ => x 1 := by funext i; fin_cases i; rfl
  have h₂ : x ∘ (1 : Fin 2).succAbove = fun _ => x 0 := by funext i; fin_cases i; rfl
  rw [Fin.sum_univ_two, Fin.prod_univ_two, h₁, h₂]
  exact congrArg (f (x 0 + x 1) * ·) (mul_comm (h (x 1)) (g (x 0)))

end MathlibExt.NumberTheory.PrimeClosure
