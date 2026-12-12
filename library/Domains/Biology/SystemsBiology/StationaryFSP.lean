/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stationary finite state projection with an unbounded weighted error ratio

One species has a birth channel of propensity `1 / (4 * (k + 1))` at population `k` and a death
channel of propensity one at positive populations. These are state-dependent propensities, not
mass-action kinetics. On `{0, …, n}`, a birth at `n` is redirected to zero. We solve the finite
stationary equations by running the unit-current recursion backwards and normalizing it. The
omitted state `n + 1` by itself precludes any uniform weighted error bound using the original
boundary `{n}`. The ordinary ℓ¹ convergence and the special case of linear weights are not at
issue. The stationary equations here are the stationary chemical master equations.
-/

@[expose] public section

noncomputable section

namespace StationaryFSP.FactorialBirthDeath

open Finset Filter ProbabilityTheory

/-- At each population `k ∈ ℕ` the birth propensity is `1 / (4(k + 1))`.
Sources: Example derived here for Gupta, Mikelson and Khammash, arXiv:1704.07259, Theorem 3.1(C). -/
def birthRate (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))

private theorem birth_pos (k : ℕ) : 0 < birthRate k := by unfold birthRate; positivity

/-- Generator on test functions: a birth at rate `1/(4(k+1))` and a death at unit rate for
`k > 0`. Natural subtraction makes the death increment zero at the origin.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (2.4); rates derived here. -/
def generator (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  birthRate k * (f (k + 1) - f k) + (f (k - 1) - f k)

/-- In the birth–death chain on `ℕ` with birth rate `1/(4(k+1))`, unit death rate for `k > 0`,
and no deaths at zero, all states communicate by positive-rate paths. The total jump rate
at every state is at most `5/4`.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, §3.1; example derived here. -/
theorem irreducible_and_bounded :
    (∀ i j : ℕ, Relation.ReflTransGen
      (fun x y ↦ (y = x + 1 ∧ 0 < birthRate x) ∨ x = y + 1) i j) ∧
    ∀ i, birthRate i + (if i = 0 then 0 else 1) ≤ 5 / 4 := by
  constructor
  · intro i j
    let R := fun x y : ℕ ↦ (y = x + 1 ∧ 0 < birthRate x) ∨ x = y + 1
    have up (k : ℕ) : Relation.ReflTransGen R 0 k := by
      induction k with
      | zero => exact .refl
      | succ k ih => exact ih.tail (Or.inl ⟨rfl, birth_pos k⟩)
    have down (k : ℕ) : Relation.ReflTransGen R k 0 := by
      induction k with
      | zero => exact .refl
      | succ k ih => exact ih.head (Or.inr rfl)
    exact (down i).trans (up j)
  · intro i
    have h : birthRate i ≤ 1 / 4 := by
      unfold birthRate
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    split_ifs <;> linarith

private theorem fact_pos (k : ℕ) : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos

private theorem fact_one_le (k : ℕ) : 1 ≤ (k.factorial : ℝ) := by
  exact_mod_cast k.factorial_pos

private theorem birth_mul_factorial (k : ℕ) :
    birthRate k * ((k + 1).factorial : ℝ) = k.factorial / 4 := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  unfold birthRate
  field_simp

/-- Let `Q` be the generator of the birth–death chain on `ℕ` with birth rate `1/(4(k+1))` and
unit death rate for `k > 0`, with no deaths at zero. The weight `V(k) = k!` is at least one,
tends to infinity with `k`, and satisfies `QV(k) ≤ 1 - V(k)/4` for every `k`, including zero.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.17); example derived here. -/
theorem factorial_drift :
    (∀ k : ℕ, 1 ≤ (k.factorial : ℝ)) ∧
    Tendsto (fun k : ℕ ↦ (k.factorial : ℝ)) atTop atTop ∧
      ∀ k, generator (fun i ↦ (i.factorial : ℝ)) k ≤ 1 - k.factorial / 4 := by
  refine ⟨fact_one_le, tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop, ?_⟩
  intro k
  obtain _ | k := k
  · norm_num [generator, birthRate]
  obtain _ | k := k
  · norm_num [generator, birthRate, Nat.factorial]
  have hd : 2 * ((k + 1).factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (fact_pos (k + 1)).le]
  change birthRate (k + 2) * (((k + 2 + 1).factorial : ℝ) - (k + 2).factorial) +
    (((k + 1).factorial : ℝ) - (k + 2).factorial) ≤ _
  rw [mul_sub, birth_mul_factorial]
  linarith [mul_nonneg (birth_pos (k + 2)).le (fact_pos (k + 2)).le]

private def weight (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ k / k.factorial

private theorem weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  exact div_pos (pow_pos (by norm_num) _) (fact_pos k)

private theorem weight_step (k : ℕ) : weight k * birthRate k = weight (k + 1) := by
  simp only [weight, birthRate, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [(fact_pos k).ne']

/-- The stationary candidate at `k` is the singleton mass of the Poisson law of mean `1/4`,
i.e. `exp(-1/4) (1/4)^k / k!`.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (1.1); example derived here. -/
def stationaryMass (k : ℕ) : ℝ := (poissonMeasure (1 / 4)).real {k}

private theorem mass_eq (k : ℕ) : stationaryMass k = Real.exp (-(1 / 4)) * weight k := by
  simp [stationaryMass, poissonMeasure_real_singleton, weight, mul_div_assoc]

/-- For the birth–death chain on `ℕ` with birth rate `b(k) = 1/(4(k+1))` and unit death rate
for `k > 0` (no deaths at zero), the Poisson masses `π(k) = exp(-1/4) (1/4)^k / k!` are
positive, sum to one, and satisfy `π(k)b(k) = π(k+1)`. This edgewise detailed balance gives
the stationary chemical master equation at zero and at every positive population.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (1.1), (2.7); example derived here. -/
theorem stationary_detailed_balance :
    HasSum stationaryMass 1 ∧ (∀ k, 0 < stationaryMass k) ∧
    (∀ k, stationaryMass k * birthRate k = stationaryMass (k + 1)) ∧
    ∀ k, stationaryMass (k + 1) * (1 + birthRate (k + 1)) =
      stationaryMass k * birthRate k + stationaryMass (k + 2) := by
  have db (k : ℕ) : stationaryMass k * birthRate k = stationaryMass (k + 1) := by
    rw [mass_eq, mul_assoc, weight_step, mass_eq]
  refine ⟨?_, fun k ↦ (mass_eq k).symm ▸ mul_pos (Real.exp_pos _) (weight_pos k), db, ?_⟩
  · change HasSum (fun k : ℕ ↦ (poissonMeasure (1 / 4)).real {k}) 1
    simp_rw [poissonMeasure_real_singleton]
    exact hasSum_one_poissonMeasure _
  · intro k
    rw [mul_add, mul_one, db k, db (k + 1)]

/-- Unnormalized stationary mass at `k`, with `m` further levels retained above it and unit
outflow from the top: `a(0,k) = 1/b(k)`, `a(m+1,k) = (a(m,k+1)+1)/b(k)`.
Sources: Derived here from the cut equations for the projection (arXiv:1704.07259, (3.14)). -/
def visitWeight : ℕ → ℕ → ℝ
  | 0, k => 1 / birthRate k
  | m + 1, k => (visitWeight m (k + 1) + 1) / birthRate k

private theorem visit_pos (m k : ℕ) : 0 < visitWeight m k := by
  induction m generalizing k with
  | zero => exact div_pos zero_lt_one (birth_pos k)
  | succ m ih => exact div_pos (by linarith [ih (k + 1)]) (birth_pos k)

/-- For `[0,n]`, the normalization constant is the sum of the unit-outflow weights
`visitWeight (n-k) k` over the retained populations `k = 0,…,n`.
Sources: Derived here from the normalization of (1.1), Gupta et al., arXiv:1704.07259. -/
def total (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), visitWeight (n - k) k

private theorem total_pos (n : ℕ) : 0 < total n :=
  (visit_pos (n - 0) 0).trans_le (single_le_sum (f := fun k ↦ visitWeight (n - k) k)
    (fun k _ ↦ (visit_pos _ k).le) (mem_range.mpr (Nat.succ_pos n)))

/-- On the truncation `{0,…,n}` with births at `n` redirected to zero, put `aₙ = 1/b(n)` and
`aₖ = (aₖ₊₁ + 1)/b(k)` backwards. The projected probability `pₙ(k)` is `aₖ / ∑ⱼ₌₀ⁿ aⱼ` inside
and zero outside. This definition includes the singleton truncation.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.14)–(3.15); recursion derived here. -/
def projectedMass (n k : ℕ) : ℝ :=
  if k ≤ n then visitWeight (n - k) k / total n else 0

private theorem p_pos {n k : ℕ} (h : k ≤ n) : 0 < projectedMass n k := by
  simp only [projectedMass, h, ↓reduceIte]
  exact div_pos (visit_pos _ _) (total_pos n)

private theorem p_nonneg (n k : ℕ) : 0 ≤ projectedMass n k := by
  by_cases h : k ≤ n
  · exact (p_pos h).le
  · simp [projectedMass, h]

private theorem normalization (n : ℕ) : ∑ k ∈ range (n + 1), projectedMass n k = 1 := by
  calc
    _ = ∑ k ∈ range (n + 1), visitWeight (n - k) k / total n := by
      apply sum_congr rfl
      intro k hk
      simp [projectedMass, Nat.le_of_lt_succ (mem_range.mp hk)]
    _ = 1 := by rw [← sum_div]; exact div_self (total_pos n).ne'

private theorem top_current (n : ℕ) : projectedMass n n * birthRate n = 1 / total n := by
  simp only [projectedMass, le_refl, ite_true, Nat.sub_self, visitWeight]
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (birth_pos n).ne']

private theorem cut_current {n k : ℕ} (h : k < n) :
    projectedMass n k * birthRate k = projectedMass n (k + 1) + 1 / total n := by
  simp only [projectedMass, h.le, Nat.succ_le_of_lt h, ↓reduceIte]
  rw [show n - k = (n - (k + 1)) + 1 by omega, visitWeight, div_mul_eq_mul_div,
    div_mul_cancel₀ _ (birth_pos k).ne', add_div]

/-- Truncate the birth–death chain with birth rate `1/(4(k+1))` and unit death rate for `k > 0`
to `{0,…,n}`, redirecting a birth at `n` to zero. The projected masses are positive on this
interval, vanish outside, and sum to one. They satisfy the stationary master equation:
averaging the redirected generator gives zero for every real test function on `ℕ`.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.14); example derived here. -/
theorem projected_stationary (n : ℕ) :
    (∀ k ≤ n, 0 < projectedMass n k) ∧ (∀ k > n, projectedMass n k = 0) ∧
    (∑ k ∈ range (n + 1), projectedMass n k) = 1 ∧
    ∀ f : ℕ → ℝ, (∑ k ∈ range (n + 1), projectedMass n k *
      (birthRate k * (f (if k = n then 0 else k + 1) - f k) + (f (k - 1) - f k))) = 0 := by
  refine ⟨fun _ h ↦ p_pos h, fun k h ↦ by simp [projectedMass, h.not_ge], normalization n, ?_⟩
  intro f
  have partialSum (m : ℕ) (hm : m ≤ n) :
      (∑ k ∈ range m, projectedMass n k * generator f k) =
        projectedMass n m * (f m - f (m - 1)) + (1 / total n) * (f m - f 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega)]
      simp only [generator, Nat.add_sub_cancel]
      linear_combination (f (m + 1) - f m) * cut_current (show m < n by omega)
  rw [sum_range_succ]
  have hi : (∑ k ∈ range n, projectedMass n k *
      (birthRate k * (f (if k = n then 0 else k + 1) - f k) + (f (k - 1) - f k))) =
      ∑ k ∈ range n, projectedMass n k * generator f k := by
    apply sum_congr rfl
    intro k hk
    simp [generator, (mem_range.mp hk).ne]
  rw [hi, partialSum n le_rfl]
  simp only [↓reduceIte]
  linear_combination (f 0 - f n) * top_current n

private theorem p_le (n k : ℕ) : projectedMass n k ≤ weight k := by
  by_cases h : k ≤ n
  · induction k with
    | zero =>
      have h0 := single_le_sum (f := projectedMass n) (fun k _ ↦ p_nonneg n k)
        (mem_range.mpr (Nat.succ_pos n))
      simpa [normalization, weight] using h0
    | succ k ih =>
      have hc := cut_current (show k < n by omega)
      rw [← weight_step]
      exact (show projectedMass n (k + 1) ≤ projectedMass n k * birthRate k by
        rw [hc]; linarith [one_div_pos.mpr (total_pos n)]).trans
          (mul_le_mul_of_nonneg_right (ih (by omega)) (birth_pos k).le)
  · simp [projectedMass, h, (weight_pos k).le]

/-- For the birth–death chain with birth rate `1/(4(k+1))` and unit death rate for `k > 0`,
retain `{0,…,n}` and redirect a birth at `n` to zero. Its projected stationary probability at
`n`, the unique exit origin, is at most `1/(4^n n!)`.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.15), (3.21); bound derived here. -/
theorem projected_boundary_le (n : ℕ) : projectedMass n n ≤ (1 / 4 : ℝ) ^ n / n.factorial :=
  p_le n n

/-- For truncation `[0,n]` and factorial weight `V`, the weighted error is the sum over all
populations of `|π(k) - pₙ(k)| k!`. The summands are summable (geometric domination).
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, §3.1, weighted norm before (3.21). -/
def weightedError (n : ℕ) : ℝ := ∑' k, |stationaryMass k - projectedMass n k| * k.factorial

/-- The convergence factor using the exit *origin* is `pₙ(n) b(n) (1+n!)`: the designated
state is zero with weight one, and the only jump out of `[0,n]` starts at `n`.
Sources: Gupta, Mikelson and Khammash, arXiv:1704.07259, (3.15), (3.21)–(3.23). -/
def originFactor (n : ℕ) : ℝ := projectedMass n n * birthRate n * (1 + n.factorial)

private theorem weighted_summable (n : ℕ) :
    Summable fun k ↦ |stationaryMass k - projectedMass n k| * (k.factorial : ℝ) := by
  have hg := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (Real.exp (-(1 / 4)) + 1)
  apply Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (fact_pos k).le) _ hg
  intro k
  have hπ := (stationary_detailed_balance.2.1 k).le
  have hp := p_nonneg n k
  have h := p_le n k
  calc
    _ ≤ (stationaryMass k + weight k) * k.factorial :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (fact_pos k).le
    _ = _ := by rw [mass_eq]; unfold weight; field_simp [(fact_pos k).ne']

private theorem exterior_atom_le (n : ℕ) :
    Real.exp (-(1 / 4)) * weight (n + 1) * (n + 1).factorial ≤ weightedError n := by
  have h := (weighted_summable n).le_tsum (n + 1) (fun k _ ↦
    mul_nonneg (abs_nonneg _) (fact_pos k).le)
  simpa only [projectedMass, Nat.not_succ_le_self, ite_false, sub_zero, mass_eq,
    abs_of_pos (mul_pos (Real.exp_pos _) (weight_pos _)), weightedError] using h

private theorem factor_pos (n : ℕ) : 0 < originFactor n :=
  mul_pos (mul_pos (p_pos le_rfl) (birth_pos n)) (by linarith [fact_pos n])

/-- Consider the birth–death chain with birth rate `b(k) = 1/(4(k+1))`, unit death rate for
`k > 0`, and stationary law `π`. Let `pₙ` be its stationary projection onto `{0,…,n}` with
births at `n` redirected to zero, extended by zero outside. For every `n`, the error
`∑ₖ |π(k) - pₙ(k)| k!` divided by the origin factor `pₙ(n)b(n)(1+n!)` is at least
`exp(-1/4) (n+1)/2`. The first omitted state `n+1` already gives this lower bound.
Sources: Counterexample derived here to Gupta, Mikelson and Khammash, arXiv:1704.07259,
Theorem 3.1(C), with the boundary of (3.21). -/
theorem error_ratio_lower_bound (n : ℕ) :
    Real.exp (-(1 / 4)) / 2 * ((n : ℝ) + 1) ≤ weightedError n / originFactor n := by
  apply (le_div_iff₀ (factor_pos n)).2
  have hu : originFactor n ≤ weight (n + 1) * (1 + n.factorial) := by
    unfold originFactor
    rw [← weight_step]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (p_le n n) (birth_pos n).le) (by positivity)
  calc
    _ ≤ Real.exp (-(1 / 4)) / 2 * ((n : ℝ) + 1) * (weight (n + 1) * (1 + n.factorial)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ Real.exp (-(1 / 4)) * weight (n + 1) * (n + 1).factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have h := mul_nonneg (show 0 ≤ Real.exp (-(1 / 4)) * weight (n + 1) * ((n : ℝ) + 1) by
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (weight_pos _).le) (by positivity))
        (sub_nonneg.mpr (fact_one_le n))
      linarith only [h]
    _ ≤ _ := exterior_atom_le n

/-- Let `π` be the stationary law of the birth–death chain on `ℕ` with birth rate
`b(k) = 1/(4(k+1))` and unit death rate for `k > 0`. Retain `{0,…,n}`, redirect births at
`n` to zero, and extend the projected stationary law `pₙ` by zero outside. The error
`∑ₖ |π(k) - pₙ(k)| k!` divided by the positive origin factor `pₙ(n)b(n)(1+n!)` tends to
infinity. No real `M` bounds the error by `M` times that factor for every `n`.
This does not concern ordinary ℓ¹ convergence or the linear-weight case.
Sources: Counterexample derived here to Gupta, Mikelson and Khammash, arXiv:1704.07259,
Theorem 3.1(C), equations (3.17), (3.21)–(3.25). -/
theorem unbounded_origin_error_ratio :
    Tendsto (fun n ↦ weightedError n / originFactor n) atTop atTop ∧
    ¬ ∃ M : ℝ, ∀ n, weightedError n ≤ M * originFactor n := by
  have ht : Tendsto (fun n : ℕ ↦ weightedError n / originFactor n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ Real.exp (-(1 / 4)) / 2 * (n : ℝ))
      (fun n ↦ le_trans (mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) ≤ n + 1)
        (by positivity)) (error_ratio_lower_bound n))
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  refine ⟨ht, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop M).exists
  exact hn.not_ge ((div_le_iff₀ (factor_pos n)).2 (hM n))

end StationaryFSP.FactorialBirthDeath
