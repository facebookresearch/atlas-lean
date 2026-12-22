/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChromosomeMissegregation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Tests for the quasi-stationary copy-number law under chromosome missegregation: the matrices
`J` and `M` for small `N`, the polynomials `P_0, …, P_8` (including a check that separates the
recurrence from the one with a plus sign), the exact case `N = 2`, where the largest root is
`(-3 + √3) / 2` and the limiting law is `(√3 - 1, 2 - √3)`, a direct check that the left
eigenvector of `M` does not depend on `p`, the degenerate sizes `N = 0` and `N = 1`, and
non-vacuity of the hypotheses for `N = 8`. -/

public section

namespace DomainsTest.Biology.CancerGenomics.ChromosomeMissegregation

open Matrix Polynomial Filter Topology Domains.Biology.CancerGenomics.ChromosomeMissegregation

/-! ### The matrices -/

/-- `J` for `N = 3`: rows are the copy numbers `1, 2, 3`. -/
example : generator 3 = !![-1, 1 / 2, 0; 1, -2, 1; 0, 3 / 2, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator]

/-- `M = I + pJ` for `N = 3` and `p = 1/4`. -/
example : transition 3 (1 / 4) = !![3 / 4, 1 / 8, 0; 1 / 4, 1 / 2, 1 / 4; 0, 3 / 8, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transition_apply, generator]

/-- `M` for `N = 2` and every `p`. -/
example (p : ℝ) : transition 2 p = !![1 - p, p / 2; p, 1 - 2 * p] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transition_apply, generator] <;> ring

/-- Positive entries of `M` for `0 < p < 1/N`: the diagonal and its neighbours. -/
example : 0 < transition 3 (1 / 4) 2 2 ∧ 0 < transition 3 (1 / 4) 0 1 ∧
    0 < transition 3 (1 / 4) 2 1 :=
  ⟨(transition_pos_iff (by norm_num) (by norm_num) _ _).2 (by decide),
    (transition_pos_iff (by norm_num) (by norm_num) _ _).2 (by decide),
    (transition_pos_iff (by norm_num) (by norm_num) _ _).2 (by decide)⟩

/-- Entries two steps from the diagonal vanish. -/
example : ¬ 0 < transition 3 (1 / 4) 0 2 := by
  rw [transition_pos_iff (by norm_num) (by norm_num)]
  decide

/-- At `p = 1/N` the diagonal entry of the last row vanishes, so the bound `p < 1/N` is sharp. -/
example : transition 3 (1 / 3) 2 2 = 0 := by
  norm_num [transition_apply_self]

/-- Row sums for `N = 3`, `p = 1/4`: deficits `p/2` and `3p/2` at the two ends, none inside. -/
example : (∑ j, transition 3 (1 / 4) 0 j) = 7 / 8 ∧ (∑ j, transition 3 (1 / 4) 1 j) = 1 ∧
    (∑ j, transition 3 (1 / 4) 2 j) = 5 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [sum_transition_row]

/-- The same row sums, computed entry by entry. -/
example : (∑ j, transition 3 (1 / 4) 2 j) = 5 / 8 := by
  simp [Fin.sum_univ_three, transition_apply, generator]
  norm_num

example : ∑ j, transition 3 (1 / 4) 0 j < 1 :=
  sum_transition_row_lt_one (by norm_num) (Or.inl rfl)

example : ∑ j, transition 3 (1 / 4) 1 j ≤ 1 := sum_transition_row_le_one (by norm_num) _

/-- For `N = 1` the single row loses `p` to the two dead states. -/
example (p : ℝ) : ∑ j, transition 1 p 0 j = 1 - p := by
  rw [sum_transition_row]
  norm_num

/-! ### The polynomials -/

example : poly 0 = 1 := rfl

example : poly 1 = X + 1 := rfl

example : poly 2 = X ^ 2 + 3 * X + C (3 / 2) := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : poly 3 = X ^ 3 + 6 * X ^ 2 + 9 * X + 3 := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : poly 4 = X ^ 4 + 10 * X ^ 3 + 30 * X ^ 2 + 30 * X + C (15 / 2) := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : poly 5 = X ^ 5 + 15 * X ^ 4 + 75 * X ^ 3 + 150 * X ^ 2 + C (225 / 2) * X +
    C (45 / 2) := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : poly 6 = X ^ 6 + 21 * X ^ 5 + C (315 / 2) * X ^ 4 + 525 * X ^ 3 +
    C (1575 / 2) * X ^ 2 + C (945 / 2) * X + C (315 / 4) := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : poly 7 = X ^ 7 + 28 * X ^ 6 + 294 * X ^ 5 + 1470 * X ^ 4 + 3675 * X ^ 3 +
    4410 * X ^ 2 + 2205 * X + 315 := by
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

/-- The printed `P_8`, whose constant term `2835/2` the recurrence with a plus sign in front of
`n(n-1)/4` would replace by `310275/2`. -/
example : (poly 8).eval 0 = 2835 / 2 ∧ (poly 8).eval 0 ≠ 310275 / 2 := by
  rw [poly_eight]
  norm_num

/-- With a plus sign, `P_2` would be `X^2 + 3X + 5/2`; the characteristic polynomial of `J` for
`N = 2` is `X^2 + 3X + 3/2`. -/
example : (generator 2).charpoly = X ^ 2 + 3 * X + C (3 / 2) := by
  rw [charpoly_generator]
  apply Polynomial.funext; intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]; ring

example : (generator 2).charpoly ≠ X ^ 2 + 3 * X + C (5 / 2) := fun h => by
  have := congrArg (Polynomial.eval 0) h
  rw [charpoly_generator] at this
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero] at this

/-- `det (x I - J) = P_N(x)` at a point, for `N = 3`. -/
example : (scalar (Fin 3) (1 : ℝ) - generator 3).det = 19 := by
  rw [det_scalar_sub_generator]
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]

example : (poly 8).Monic ∧ (poly 8).natDegree = 8 := poly_monic_natDegree 8

/-! ### The exact case `N = 2` -/

/-- The largest root of `P_2 = X^2 + 3X + 3/2`. -/
noncomputable def α₂ : ℝ := (-3 + √3) / 2

theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem isGreatest_α₂ : IsGreatest {x | (poly 2).eval x = 0} α₂ := by
  have h3 := sqrt_three_sq
  have hs := Real.sqrt_nonneg 3
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [Set.mem_ofPred_eq]
    norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero, α₂]
    nlinarith
  · simp only [Set.mem_ofPred_eq] at hx
    norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero] at hx
    simp only [α₂]
    nlinarith [sq_nonneg (x + 3 / 2)]

/-- The other root `(-3 - √3) / 2` is a root but not the largest. -/
example : (poly 2).eval ((-3 - √3) / 2) = 0 ∧ (-3 - √3) / 2 < α₂ := by
  have h3 := sqrt_three_sq
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_⟩
  · norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]
    nlinarith
  · simp only [α₂]; linarith

/-- The positive left eigenvector at the largest root, `u = (1, (√3 - 1)/2)`. -/
theorem weight_α₂ : weight 2 α₂ = ![1, (√3 - 1) / 2] := by
  funext k
  fin_cases k
  · norm_num [weight, eval_poly_zero]
  · norm_num [weight, eval_poly_one, α₂, Nat.factorial]
    ring

example (k : Fin 2) : 0 < weight 2 α₂ k := weight_pos isGreatest_α₂ k

/-- The limiting law for `N = 2`. -/
theorem quasiStationary_α₂ : quasiStationary 2 α₂ = ![√3 - 1, 2 - √3] := by
  have h3 := sqrt_three_sq
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hd : (1 : ℝ) + (√3 - 1) / 2 ≠ 0 := by linarith
  funext k
  simp only [quasiStationary, weight_α₂, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [div_eq_iff hd]
    nlinarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_eq_iff hd]
    nlinarith

/-- From either founder and for `p = 1/4`, the fraction of viable cells with one copy tends to
`√3 - 1`. -/
example (i : Fin 2) : Tendsto (fun g => viableLaw 2 (1 / 4) i g 0) atTop (𝓝 (√3 - 1)) := by
  have := tendsto_viableLaw (p := 1 / 4) (by norm_num) (by norm_num) isGreatest_α₂ i 0
  rwa [quasiStationary_α₂] at this

/-- **Independence of `p`, checked directly.** For every real `p`, `(1, (√3 - 1)/2)` is a left
eigenvector of the explicit matrix `M` for `N = 2` with eigenvalue `1 + pα₂`. -/
example (p : ℝ) :
    ![1, (√3 - 1) / 2] ᵥ* !![1 - p, p / 2; p, 1 - 2 * p] =
      (1 + p * α₂) • ![1, (√3 - 1) / 2] := by
  have h3 := sqrt_three_sq
  funext j
  fin_cases j
  · simp [vecMul, dotProduct, Fin.sum_univ_two, α₂]
    ring
  · simp [vecMul, dotProduct, Fin.sum_univ_two, α₂]
    linear_combination (-p / 4) * h3

/-- The same eigenvector for two different rates, from the general theorem. -/
example : weight 2 α₂ ᵥ* transition 2 (1 / 10) = (1 + 1 / 10 * α₂) • weight 2 α₂ ∧
    weight 2 α₂ ᵥ* transition 2 (1 / 3) = (1 + 1 / 3 * α₂) • weight 2 α₂ :=
  ⟨weight_vecMul_transition isGreatest_α₂.1 _, weight_vecMul_transition isGreatest_α₂.1 _⟩

/-- Growth factor per generation for `N = 2`, `p = 1/4`. -/
example (i : Fin 2) : Tendsto (fun g => viableCount 2 (1 / 4) i (g + 1) / viableCount 2 (1 / 4) i g)
    atTop (𝓝 (2 * (1 + 1 / 4 * α₂))) :=
  tendsto_viableCount_ratio (by norm_num) (by norm_num) isGreatest_α₂ i

/-- Twenty-three independent chromosome types. -/
example (n : Fin 23 → Fin 2) :
    Tendsto (fun g => viableCountProd 2 (1 / 4) n (g + 1) / viableCountProd 2 (1 / 4) n g)
      atTop (𝓝 (2 * (1 + 1 / 4 * α₂) ^ 23)) := by
  simpa using tendsto_viableCountProd_ratio (by norm_num) (by norm_num) isGreatest_α₂ n

/-- The law decreases in the copy number: `2 - √3 < √3 - 1`. -/
example : quasiStationary 2 α₂ 1 < quasiStationary 2 α₂ 0 :=
  quasiStationary_lt isGreatest_α₂ (by decide)

/-! ### Degenerate sizes -/

/-- For `N = 0` there is no root, so the hypotheses of the main theorems cannot hold. -/
example : ¬ ∃ α, IsGreatest {x | (poly 0).eval x = 0} α := by
  rintro ⟨α, hα, -⟩
  simp [eval_poly_zero] at hα

/-- For `N = 1` the largest root is `-1` and the limiting law is the point mass at one copy. -/
example : IsGreatest {x | (poly 1).eval x = 0} (-1) ∧ quasiStationary 1 (-1) 0 = 1 := by
  refine ⟨⟨by simp [eval_poly_one], fun x hx => ?_⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, eval_poly_one] at hx
    linarith
  · simp [quasiStationary, weight, eval_poly_zero]

/-! ### Non-vacuity for `N = 8` -/

/-- The hypotheses of the main theorem hold for `N = 8` and `p = 1/10`. -/
example : ∃ α : ℝ, IsGreatest {x | (poly 8).eval x = 0} α ∧
    (∀ i j : Fin 8, Tendsto (fun g => viableLaw 8 (1 / 10) i g j) atTop
      (𝓝 (quasiStationary 8 α j))) ∧
    quasiStationary 8 α 1 < quasiStationary 8 α 0 := by
  obtain ⟨α, hα⟩ := exists_isGreatest_root (N := 8) (by norm_num)
  exact ⟨α, hα, tendsto_viableLaw (by norm_num) (by norm_num) hα,
    quasiStationary_lt hα (by decide)⟩

/-- The largest root of `P_8` lies in `(-21/100, -1/5)`. -/
example (α : ℝ) (hα : IsGreatest {x | (poly 8).eval x = 0} α) : -21 / 100 < α ∧ α < -1 / 5 := by
  have h8 : ∀ x : ℝ, (poly 8).eval x = x ^ 8 + 36 * x ^ 7 + 504 * x ^ 6 + 3528 * x ^ 5 +
      13230 * x ^ 4 + 26460 * x ^ 3 + 26460 * x ^ 2 + 11340 * x + 2835 / 2 := fun x => by
    rw [poly_eight]; simp
  refine ⟨?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo ((poly 8).eval (-21 / 100)) ((poly 8).eval 0) := by
      rw [h8, h8]; constructor <;> norm_num
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by norm_num : (-21 / 100 : ℝ) ≤ 0)
      (poly 8).continuous.continuousOn hmem
    exact hr.1.trans_le (hα.2 hr0)
  · have hroot : (poly 8).eval α = 0 := hα.1
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ α = t - 1 / 5 := ⟨α + 1 / 5, by linarith, by ring⟩
    rw [h8] at hroot
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5,
      pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

end DomainsTest.Biology.CancerGenomics.ChromosomeMissegregation
