/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OptimalDesignPolicyIteration
import Mathlib.Tactic

/-!
# Tests for policy iteration from the points of an optimal design

* One constant feature (all pairs aggregated into one value): the information matrix is `1`, the
  sensitivities are `1`, and the extrapolation bound `ε + (ε + β)` is attained.
* The tabular case `φ z = e_z` with the uniform design on two points: the sensitivities are `2`,
  so the bound is `ε + (ε + β) √2`, but the estimate reproduces the data exactly.
* A bad design on two points with features `1` and `1/10`, all weight on the small feature: the
  sensitivity at the other point is `100` and an error `1` in the data becomes an error `10`,
  attaining `β √g`. The design with all weight on the large feature has sensitivities at most `1`.
* With the design of Kiefer and Wolfowitz, `g = d`.
-/

open Matrix Finset OptimalDesign

namespace CSLibExtTest.Algorithms.Lean.MDP.OptimalDesignPolicyIterationTests

/-! ### One constant feature -/

/-- The constant feature `1` on two points. -/
noncomputable def const : Fin 2 → Fin 1 → ℝ := fun _ => ![1]

/-- All weight on the first point. -/
noncomputable def first : Fin 2 → ℝ := ![1, 0]

theorem first_design : (∀ z, 0 ≤ first z) ∧ ∑ z, first z = 1 :=
  ⟨fun z => by fin_cases z <;> norm_num [first], by norm_num [first, Fin.sum_univ_two]⟩

theorem informationMatrix_const : informationMatrix const first = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [informationMatrix, const, first, Fin.sum_univ_two, vecMulVec]

theorem sensitivity_const (z : Fin 2) : sensitivity const first z = 1 := by
  simp [sensitivity, informationMatrix_const, const]

-- With `q = (-1, 1)`, `θ = 0`, `ε = 1` and data `-3/2` at the first point (`β = 1/2`), the
-- extrapolation `-3/2` misses `q` at the second point by `5/2 = ε + (ε + β)`.
example :
    let q' : Fin 2 → ℝ := ![-3 / 2, 7]
    let θ' := (informationMatrix const first)⁻¹ *ᵥ ∑ y, (first y * q' y) • const y
    θ' = ![-3 / 2] ∧ |const 1 ⬝ᵥ θ' - 1| = 5 / 2 ∧
      |const 1 ⬝ᵥ θ' - 1| ≤ 1 + (1 + 1 / 2) * √1 := by
  intro q' θ'
  have hθ : θ' = ![-3 / 2] := by
    simp only [θ', informationMatrix_const, inv_one, one_mulVec]
    ext i
    fin_cases i
    simp [q', first, const, Fin.sum_univ_two]
  refine ⟨hθ, ?_, ?_⟩
  · rw [hθ]
    norm_num [const]
  · exact abs_inner_leastSquares_sub_le const first_design
      (by rw [informationMatrix_const]; exact isUnit_one) (g := 1)
      (fun z => (sensitivity_const z).le) (q := ![-1, 1]) (θ := ![0])
      (fun z => by fin_cases z <;> norm_num [const])
      (fun z hz => by
        fin_cases z
        · norm_num [q']
        · norm_num [first] at hz) 1

/-! ### The tabular case -/

/-- The unit vectors of the plane. -/
noncomputable def unit : Fin 2 → Fin 2 → ℝ := fun z => Pi.single z 1

/-- The uniform design. -/
noncomputable def uniform : Fin 2 → ℝ := fun _ => 1 / 2

theorem informationMatrix_unit : informationMatrix unit uniform = (1 / 2 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [informationMatrix, unit, uniform, vecMulVec, Pi.single_apply]

theorem inv_informationMatrix_unit : (informationMatrix unit uniform)⁻¹ = (2 : ℝ) • 1 := by
  rw [informationMatrix_unit]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, one_mul]
  norm_num

-- The sensitivities are `2`, but the estimate reproduces the data.
example (q' : Fin 2 → ℝ) (z : Fin 2) :
    sensitivity unit uniform z = 2 ∧
      unit z ⬝ᵥ ((informationMatrix unit uniform)⁻¹ *ᵥ ∑ y, (uniform y * q' y) • unit y) =
        q' z := by
  constructor
  · rw [sensitivity, inv_informationMatrix_unit]
    fin_cases z <;> simp [unit]
  · rw [inv_informationMatrix_unit]
    fin_cases z <;> simp [unit, uniform, smul_mulVec, Fin.sum_univ_two]

/-! ### A bad design -/

/-- The features `1` and `1/10`. -/
noncomputable def tilt : Fin 2 → Fin 1 → ℝ := ![![1], ![1 / 10]]

/-- All weight on the second point. -/
noncomputable def second : Fin 2 → ℝ := ![0, 1]

theorem informationMatrix_tilt_second : informationMatrix tilt second = !![1 / 100] := by
  ext i j
  fin_cases i; fin_cases j
  simp [informationMatrix, tilt, second, Fin.sum_univ_two, vecMulVec]
  norm_num

theorem inv_informationMatrix_tilt_second : (informationMatrix tilt second)⁻¹ = !![100] := by
  rw [informationMatrix_tilt_second]
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp

-- The sensitivity at the first point is `100`, and with `q = 0` and data `1` at the second point
-- (`ε = 0`, `β = 1`) the extrapolation at the first point is `10 = β √100`.
example :
    sensitivity tilt second 0 = 100 ∧
      tilt 0 ⬝ᵥ ((informationMatrix tilt second)⁻¹ *ᵥ
        ∑ y, (second y * (![0, 1] : Fin 2 → ℝ) y) • tilt y) = 10 := by
  rw [sensitivity, inv_informationMatrix_tilt_second]
  constructor
  · simp [tilt, vecHead]
  · simp [tilt, second, Fin.sum_univ_two, vecHead]
    norm_num

-- With all weight on the first point, every sensitivity is at most `1`.
example (z : Fin 2) : sensitivity tilt first z ≤ 1 := by
  have hM : informationMatrix tilt first = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [informationMatrix, tilt, first, Fin.sum_univ_two, vecMulVec]
  rw [sensitivity, hM, inv_one, one_mulVec]
  fin_cases z
  · simp [tilt]
  · simp [tilt]
    norm_num

/-! ### The design of Kiefer and Wolfowitz -/

-- For features spanning `ℝ^d`, some design extrapolates every approximately linear function from
-- its points of positive weight within `ε + (ε + β) √d`.
example {Z : Type*} [Fintype Z] [Nonempty Z] {d : ℕ} (φ : Z → Fin d → ℝ)
    (hφ : Submodule.span ℝ (Set.range φ) = ⊤) :
    ∃ w : Z → ℝ, ((∀ z, 0 ≤ w z) ∧ ∑ z, w z = 1) ∧ ∀ (q q' : Z → ℝ) (θ : Fin d → ℝ) (ε β : ℝ),
      (∀ z, |q z - φ z ⬝ᵥ θ| ≤ ε) → (∀ z, 0 < w z → |q' z - q z| ≤ β) → ∀ z,
        |φ z ⬝ᵥ ((informationMatrix φ w)⁻¹ *ᵥ ∑ y, (w y * q' y) • φ y) - q z| ≤
          ε + (ε + β) * √d := by
  obtain ⟨w, hw, hM, -, hsup⟩ := (kieferWolfowitz φ hφ).1
  refine ⟨w, hw, fun q q' θ ε β hε hβ z => abs_inner_leastSquares_sub_le φ hw hM
    (fun y => ?_) hε hβ z⟩
  rw [← hsup]
  exact le_ciSup (Set.finite_range _).bddAbove y

end CSLibExtTest.Algorithms.Lean.MDP.OptimalDesignPolicyIterationTests
