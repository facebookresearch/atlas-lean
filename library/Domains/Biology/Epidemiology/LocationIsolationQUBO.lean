/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# QUBO formulation of optimal location isolation in network SIS epidemics

A population is split into locations `i`, of sizes `n i > 0`, coupled by a nonnegative mobility
matrix `A` with `A i i = 0`. In the discrete-time network SIS model with recovery probability `μ`
and infection rate `lam`, the number `x i` of infected individuals in location `i` becomes
`(1 - μ) x i + lam / n i * (n i - x i) * α i`, where the infection force
`α i = x i + (1 - u i) * ∑ j, A i j * x j` is reduced by the binary control `u i`, which isolates
location `i` when `u i = 1`. Over a window of `T` steps the cost is
`∑ t = 1..T, ∑ i, x i t + γ * ∑ i, n i * u i`.

## Main definitions

* `step n A μ lam u x`: one step of the controlled dynamics.
* `box n`: the box `∏ i, [0, n i]` of admissible states.
* `cost n A μ lam γ T x₀ u`: the cost of the control `u` over `T` steps from the state `x₀`.
* `linearCoeff`, `quadCoeff`: the coefficients `P i` and `Q i j` of the QUBO objective
  `quboObjective P Q z = ∑ i, P i * z i + ∑ i, ∑ j ≠ i, Q i j * z i * z j`.

## Main statements

* `step_mem_box`: for `0 ≤ μ ≤ 1`, `0 ≤ lam` and `lam ≤ min i, (1 + ∑ j, A i j * n j / n i)⁻¹`,
  the box is positively invariant.
* `cost_two_eq_quboObjective`: for `T = 2`, the cost of a binary control `u` equals a constant
  plus the QUBO objective at `z = 1 - u`.
* `cost_two_isMin_iff`: hence a binary control `u` is optimal if and only if `1 - u` minimizes
  the QUBO objective over binary vectors.

## References

* L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
  Formulation for Network Epidemic Control", arXiv:2509.00337 (2025),
  <https://doi.org/10.48550/arXiv.2509.00337>, Section II (Equations (1)–(5), Proposition 1),
  Section III (Equation (6), Problem 1) and Section IV (Theorem 1 and Equations (10)–(11)). The
  published version is in the
  2025 IEEE 64th Conference on Decision and Control (CDC),
  <https://doi.org/10.1109/cdc57313.2025.11312245>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.LocationIsolationQUBO

open Finset

variable {ι : Type*} [Fintype ι]

/-- The infection force `α i = x i + (1 - u i) ∑ j, A i j * x j` in location `i` under the
control `u`, where `x i` is the number of infected individuals in location `i` and `A` is the
mobility matrix. The factor `1 - u i` removes the imported infection when `u i = 1`.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II, Equations (2) and
(5), <https://doi.org/10.48550/arXiv.2509.00337>. -/
def infectionForce (A : Matrix ι ι ℝ) (u x : ι → ℝ) (i : ι) : ℝ :=
  x i + (1 - u i) * ∑ j, A i j * x j

/-- One step of the controlled network SIS model:
`x i ↦ (1 - μ) * x i + lam / n i * (n i - x i) * α i`, where `n i` is the size of location `i`,
`μ` the recovery probability and `lam` the infection rate.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II, Equations (1) and
(5), <https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def step (n : ι → ℝ) (A : Matrix ι ι ℝ) (μ lam : ℝ) (u x : ι → ℝ) : ι → ℝ :=
  fun i => (1 - μ) * x i + lam / n i * (n i - x i) * infectionForce A u x i

/-- The box `∏ i, [0, n i]` of the states in which every location has between `0` and `n i`
infected individuals.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II, Proposition 1, where
the box is `D`, <https://doi.org/10.48550/arXiv.2509.00337>. -/
def box (n : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ n i}

/-- A control is binary when each location is either open (`u i = 0`) or isolated (`u i = 1`).

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II-C, Equation (4),
<https://doi.org/10.48550/arXiv.2509.00337>. -/
def IsBinary (u : ι → ℝ) : Prop := ∀ i, u i = 0 ∨ u i = 1

/-- The cost of the control `u` over a window of `T` steps from the state `x₀`:
`∑ t = 1..T, ∑ i, x i t + γ * ∑ i, n i * u i`, where `x t` is the state after `t` steps of
`step n A μ lam u`.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section III, Equation (6) and
Problem 1, <https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def cost (n : ι → ℝ) (A : Matrix ι ι ℝ) (μ lam γ : ℝ) (T : ℕ) (x₀ u : ι → ℝ) : ℝ :=
  ∑ t ∈ range T, ∑ i, (step n A μ lam u)^[t + 1] x₀ i + γ * ∑ i, n i * u i

/-- The initial susceptible fraction `a i = 1 - x₀ i / n i` of location `i`.

Source: derived here from L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A
Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV,
Equations (10) and (11), whose factor `1 - x̄ i / n i` this names,
<https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def susceptibleFraction (n x₀ : ι → ℝ) (i : ι) : ℝ := 1 - x₀ i / n i

/-- The imported infection force `s i = ∑ j, A i j * x₀ j` of location `i` at time `0`.

Source: derived here from L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A
Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV,
Equations (10) and (11), whose sum `∑ j, A i j * x̄ j` this names,
<https://doi.org/10.48550/arXiv.2509.00337>. -/
def importedForce (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x₀ j

/-- The number `c i = x₀ i * (1 - μ + lam * a i)` of infected individuals in location `i` after
one step when `i` is isolated.

Source: derived here from L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A
Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV,
Equation (10) with `u i = 1`, <https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def isolatedInfected (n : ι → ℝ) (μ lam : ℝ) (x₀ : ι → ℝ) (i : ι) : ℝ :=
  x₀ i * (1 - μ + lam * susceptibleFraction n x₀ i)

/-- The linear coefficient `P i` of the QUBO objective, with `a i`, `s i` and `c i` the initial
susceptible fraction, imported force and isolated one-step infected count of location `i`:
`lam * a i * s i * (2 - μ + lam * (1 - (2 * c i + lam * a i * s i) / n i))`
`+ lam * (1 - (c i + lam * a i * s i) / n i) * ∑ j, A i j * c j - γ * n i`.

Source: derived here from L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A
Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV,
Equations (10) and (11); the coefficient (9a) printed there differs,
<https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def linearCoeff (n : ι → ℝ) (A : Matrix ι ι ℝ) (μ lam γ : ℝ) (x₀ : ι → ℝ)
    (i : ι) : ℝ :=
  lam * susceptibleFraction n x₀ i * importedForce A x₀ i *
      (2 - μ + lam * (1 - (2 * isolatedInfected n μ lam x₀ i +
        lam * susceptibleFraction n x₀ i * importedForce A x₀ i) / n i)) +
    lam * (1 - (isolatedInfected n μ lam x₀ i +
        lam * susceptibleFraction n x₀ i * importedForce A x₀ i) / n i) *
      ∑ j, A i j * isolatedInfected n μ lam x₀ j - γ * n i

/-- The quadratic coefficient `Q i j` of the QUBO objective:
`lam ^ 2 * A i j * (1 - x₀ i / n i * (1 - μ + lam * (1 - x₀ i / n i))`
`- lam / n i * (1 - x₀ i / n i) * ∑ k, A i k * x₀ k) * (1 - x₀ j / n j) * ∑ k, A j k * x₀ k`.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV, Theorem 1, Equation
(9b), <https://doi.org/10.48550/arXiv.2509.00337>. -/
noncomputable def quadCoeff (n : ι → ℝ) (A : Matrix ι ι ℝ) (μ lam : ℝ) (x₀ : ι → ℝ)
    (i j : ι) : ℝ :=
  lam ^ 2 * A i j *
    (1 - x₀ i / n i * (1 - μ + lam * (1 - x₀ i / n i)) -
      lam / n i * (1 - x₀ i / n i) * ∑ k, A i k * x₀ k) *
    (1 - x₀ j / n j) * ∑ k, A j k * x₀ k

/-- The QUBO objective `∑ i, P i * z i + ∑ i, ∑ j ≠ i, Q i j * z i * z j`.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV, Theorem 1, Equation
(8), <https://doi.org/10.48550/arXiv.2509.00337>. -/
def quboObjective [DecidableEq ι] (P : ι → ℝ) (Q : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, P i * z i + ∑ i, ∑ j ∈ univ.erase i, Q i j * z i * z j

/-- **Positive invariance of the box.** Let the locations have sizes `n i > 0`, the mobility matrix
`A` be nonnegative, the recovery probability `μ` lie in `[0, 1]`, and the infection rate satisfy
`0 ≤ lam ≤ (1 + ∑ j, A i j * n j / n i)⁻¹` for every location `i`. Then the box `∏ i, [0, n i]`
is positively invariant under the dynamics `step`, with every binary control.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II, Proposition 1. The
source prints the bound with a maximum over the locations, which does not suffice (see the tests);
the bound for every location is derived here, <https://doi.org/10.48550/arXiv.2509.00337>. -/
theorem step_mem_box {n : ι → ℝ} {A : Matrix ι ι ℝ} {μ lam : ℝ} (hn : ∀ i, 0 < n i)
    (hA : ∀ i j, 0 ≤ A i j) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hlam₀ : 0 ≤ lam)
    (hlam : ∀ i, lam ≤ (1 + ∑ j, A i j * n j / n i)⁻¹) {u : ι → ℝ} (hu : IsBinary u)
    {x : ι → ℝ} (hx : x ∈ box n) : step n A μ lam u x ∈ box n := by
  intro i
  obtain ⟨hx0, hxn⟩ := hx i
  have hu1 : 0 ≤ 1 - u i ∧ 1 - u i ≤ 1 := by
    rcases hu i with h | h <;> simp [h]
  have hsum_nonneg : 0 ≤ ∑ j, A i j * x j :=
    sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j).1
  have hsum_le : ∑ j, A i j * x j ≤ ∑ j, A i j * n j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (hA i j)
  have hα0 : 0 ≤ infectionForce A u x i := by
    unfold infectionForce
    exact add_nonneg hx0 (mul_nonneg hu1.1 hsum_nonneg)
  have hα1 : infectionForce A u x i ≤ n i + ∑ j, A i j * n j := by
    unfold infectionForce
    have : (1 - u i) * ∑ j, A i j * x j ≤ ∑ j, A i j * n j :=
      (mul_le_of_le_one_left hsum_nonneg hu1.2).trans hsum_le
    linarith
  have hnpos := hn i
  have hS : 0 ≤ ∑ j, A i j * n j / n i :=
    sum_nonneg fun j _ => div_nonneg (mul_nonneg (hA i j) (hn j).le) hnpos.le
  have hpos : 0 < 1 + ∑ j, A i j * n j / n i := by linarith
  have hlam1 : lam * (1 + ∑ j, A i j * n j / n i) ≤ 1 := by
    calc lam * (1 + ∑ j, A i j * n j / n i)
        ≤ (1 + ∑ j, A i j * n j / n i)⁻¹ * (1 + ∑ j, A i j * n j / n i) :=
          mul_le_mul_of_nonneg_right (hlam i) hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hsumdiv : ∑ j, A i j * n j / n i = (∑ j, A i j * n j) / n i := by
    rw [Finset.sum_div]
  rw [hsumdiv] at hlam1
  have hlamα : lam * infectionForce A u x i ≤ n i := by
    have h1 : lam * infectionForce A u x i ≤ lam * (n i + ∑ j, A i j * n j) :=
      mul_le_mul_of_nonneg_left hα1 hlam₀
    have h2 : lam * (n i + ∑ j, A i j * n j) = n i * (lam * (1 + (∑ j, A i j * n j) / n i)) := by
      field_simp
    have h3 : n i * (lam * (1 + (∑ j, A i j * n j) / n i)) ≤ n i * 1 :=
      mul_le_mul_of_nonneg_left hlam1 hnpos.le
    linarith
  have hterm0 : 0 ≤ lam / n i * (n i - x i) * infectionForce A u x i :=
    mul_nonneg (mul_nonneg (div_nonneg hlam₀ hnpos.le) (by linarith)) hα0
  have hterm1 : lam / n i * (n i - x i) * infectionForce A u x i ≤ n i - x i := by
    have : lam / n i * (n i - x i) * infectionForce A u x i =
        (n i - x i) / n i * (lam * infectionForce A u x i) := by ring
    rw [this]
    calc (n i - x i) / n i * (lam * infectionForce A u x i)
        ≤ (n i - x i) / n i * n i :=
          mul_le_mul_of_nonneg_left hlamα (div_nonneg (by linarith) hnpos.le)
      _ = n i - x i := by field_simp
  unfold step
  constructor
  · have : 0 ≤ (1 - μ) * x i := mul_nonneg (by linarith) hx0
    linarith
  · have : 0 ≤ μ * x i := mul_nonneg hμ₀ hx0
    nlinarith

/-- The algebraic core of `cost_two_eq_quboObjective` for one location. With `z = 1 - u i`
binary (`z * z = z`), `c`, `b`, `K` and `W` the isolated one-step count, the one-step gain, the
imported force from the isolated one-step counts and the quadratic term, and `ν = (n i)⁻¹`, the
two-step infected count of the location is affine in `z` and quadratic through `z * W`. -/
private theorem two_step_identity (c b K W ν lam μ z : ℝ) (hz : z * z = z) :
    (c + b * z) + ((1 - μ) * (c + b * z) +
        lam * (1 - (c + b * z) * ν) * ((c + b * z) + z * (K + lam * W))) =
      ((2 - μ) * c + lam * (1 - c * ν) * c) +
        ((2 - μ) * b + lam * b * (1 - (2 * c + b) * ν) + lam * (1 - (c + b) * ν) * K) * z +
        lam ^ 2 * (1 - (c + b) * ν) * z * W := by
  linear_combination (-lam * b * (b + K + lam * W) * ν) * hz

/-- One step from the initial state `x₀` under a binary control: with `z i = 1 - u i`, the
number of infected individuals in location `i` is `c i + lam * a i * s i * z i`. -/
private theorem step_apply {n : ι → ℝ} (hn : ∀ i, 0 < n i) (A : Matrix ι ι ℝ) (μ lam : ℝ)
    (x₀ u : ι → ℝ) (i : ι) :
    step n A μ lam u x₀ i = isolatedInfected n μ lam x₀ i +
      lam * susceptibleFraction n x₀ i * importedForce A x₀ i * (1 - u i) := by
  have := (hn i).ne'
  unfold step infectionForce isolatedInfected susceptibleFraction importedForce
  field_simp
  ring

/-- **The cost over two steps is a QUBO.** Let the location sizes `n i` be positive and
`A i i = 0`. Then for every initial state `x₀` there is a constant `c` such that, for every
binary control `u`, the cost `cost n A μ lam γ 2 x₀ u` of the controlled network SIS model over
two steps equals `c` plus the QUBO objective with the coefficients `linearCoeff` and `quadCoeff`
at `z = 1 - u`.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV, Theorem 1, with the
linear coefficient derived here from Equations (10) and (11) as the coefficient (9a) printed there
differs, <https://doi.org/10.48550/arXiv.2509.00337>. -/
theorem cost_two_eq_quboObjective [DecidableEq ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i) {A : Matrix ι ι ℝ}
    (hA : ∀ i, A i i = 0) (μ lam γ : ℝ) (x₀ : ι → ℝ) :
    ∃ c : ℝ, ∀ u : ι → ℝ, IsBinary u →
      cost n A μ lam γ 2 x₀ u = c +
        quboObjective (linearCoeff n A μ lam γ x₀) (quadCoeff n A μ lam x₀) (fun i => 1 - u i) := by
  set C : ι → ℝ := fun i => (2 - μ) * isolatedInfected n μ lam x₀ i +
    lam * (1 - isolatedInfected n μ lam x₀ i * (n i)⁻¹) * isolatedInfected n μ lam x₀ i with hC
  refine ⟨∑ i, C i + γ * ∑ i, n i, fun u hu => ?_⟩
  have hz : ∀ i, (1 - u i) * (1 - u i) = 1 - u i := fun i => by
    rcases hu i with h | h <;> simp [h]
  -- The state after one step.
  have h1 : ∀ i, step n A μ lam u x₀ i = isolatedInfected n μ lam x₀ i +
      lam * susceptibleFraction n x₀ i * importedForce A x₀ i * (1 - u i) :=
    step_apply hn A μ lam x₀ u
  -- The state after two steps.
  have h2 : ∀ i, step n A μ lam u (step n A μ lam u x₀) i =
      (1 - μ) * step n A μ lam u x₀ i +
      lam * (1 - step n A μ lam u x₀ i * (n i)⁻¹) *
        (step n A μ lam u x₀ i + (1 - u i) * ∑ j, A i j * step n A μ lam u x₀ j) := by
    intro i
    have := (hn i).ne'
    unfold step infectionForce
    field_simp
  -- The per-location identity.
  have key : ∀ i, step n A μ lam u x₀ i + step n A μ lam u (step n A μ lam u x₀) i =
      C i + (linearCoeff n A μ lam γ x₀ i + γ * n i) * (1 - u i) +
        ∑ j ∈ univ.erase i, quadCoeff n A μ lam x₀ i j * (1 - u i) * (1 - u j) := by
    intro i
    have hsum : ∑ j, A i j * step n A μ lam u x₀ j =
        ∑ j, A i j * isolatedInfected n μ lam x₀ j +
          lam * ∑ j, A i j * (susceptibleFraction n x₀ j * importedForce A x₀ j) * (1 - u j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1 j]
      ring
    have hQ : ∀ j, quadCoeff n A μ lam x₀ i j =
        lam ^ 2 * (1 - (isolatedInfected n μ lam x₀ i +
          lam * susceptibleFraction n x₀ i * importedForce A x₀ i) * (n i)⁻¹) *
          (A i j * (susceptibleFraction n x₀ j * importedForce A x₀ j)) := by
      intro j
      unfold quadCoeff isolatedInfected susceptibleFraction importedForce
      ring
    have hQii : quadCoeff n A μ lam x₀ i i = 0 := by
      rw [hQ i, hA i]; ring
    have hQsum : ∑ j ∈ univ.erase i, quadCoeff n A μ lam x₀ i j * (1 - u i) * (1 - u j) =
        lam ^ 2 * (1 - (isolatedInfected n μ lam x₀ i +
          lam * susceptibleFraction n x₀ i * importedForce A x₀ i) * (n i)⁻¹) * (1 - u i) *
          ∑ j, A i j * (susceptibleFraction n x₀ j * importedForce A x₀ j) * (1 - u j) := by
      rw [Finset.sum_erase _ (by simp [hQii])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hQ j]
      ring
    rw [hQsum, h2 i, hsum, h1 i]
    have := two_step_identity (isolatedInfected n μ lam x₀ i)
      (lam * susceptibleFraction n x₀ i * importedForce A x₀ i)
      (∑ j, A i j * isolatedInfected n μ lam x₀ j)
      (∑ j, A i j * (susceptibleFraction n x₀ j * importedForce A x₀ j) * (1 - u j))
      (n i)⁻¹ lam μ (1 - u i) (hz i)
    rw [this]
    simp only [hC]
    unfold linearCoeff
    ring
  have hcost : cost n A μ lam γ 2 x₀ u =
      ∑ i, (step n A μ lam u x₀ i + step n A μ lam u (step n A μ lam u x₀) i) +
        γ * ∑ i, n i * u i := by
    simp [cost, Finset.sum_range_succ, Function.iterate_succ, Finset.sum_add_distrib]
  rw [hcost, Finset.sum_congr rfl fun i _ => key i]
  unfold quboObjective
  simp only [Finset.sum_add_distrib, add_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have e : ∑ x, γ * n x * u x = γ * ∑ x, n x * u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  ring

omit [Fintype ι] in
/-- The complement `1 - z` of a binary vector is binary.

Source: derived here from L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A
Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section II-C,
Equation (4), <https://doi.org/10.48550/arXiv.2509.00337>. -/
theorem IsBinary.one_sub {z : ι → ℝ} (hz : IsBinary z) : IsBinary fun i => 1 - z i := fun i => by
  rcases hz i with h | h <;> simp [h]

/-- **A binary control is optimal if and only if its complement minimizes the QUBO.** Under the
hypotheses of `cost_two_eq_quboObjective`, a binary control `u` minimizes the cost over two steps
among the binary controls if and only if `z = 1 - u` minimizes the QUBO objective with the
coefficients `linearCoeff` and `quadCoeff` among the binary vectors.

Source: L. Zino, M. Boggio, D. Volpe, G. Orlandi, G. Turvani and C. Novara, "A Quantum-Compliant
Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section IV, Theorem 1, with the
linear coefficient derived here, <https://doi.org/10.48550/arXiv.2509.00337>. -/
theorem cost_two_isMin_iff [DecidableEq ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i) {A : Matrix ι ι ℝ}
    (hA : ∀ i, A i i = 0) (μ lam γ : ℝ) (x₀ : ι → ℝ) {u : ι → ℝ} (hu : IsBinary u) :
    (∀ v, IsBinary v → cost n A μ lam γ 2 x₀ u ≤ cost n A μ lam γ 2 x₀ v) ↔
      ∀ z, IsBinary z →
        quboObjective (linearCoeff n A μ lam γ x₀) (quadCoeff n A μ lam x₀) (fun i => 1 - u i) ≤
          quboObjective (linearCoeff n A μ lam γ x₀) (quadCoeff n A μ lam x₀) z := by
  obtain ⟨c, hc⟩ := cost_two_eq_quboObjective hn hA μ lam γ x₀
  constructor
  · intro h z hz
    have h' := h (fun i => 1 - z i) hz.one_sub
    rw [hc u hu, hc _ hz.one_sub] at h'
    have e : (fun i => 1 - (1 - z i)) = z := by ext i; ring
    rw [e] at h'
    linarith
  · intro h v hv
    have h' := h (fun i => 1 - v i) hv.one_sub
    rw [hc u hu, hc v hv]
    linarith

end Domains.Biology.Epidemiology.LocationIsolationQUBO
