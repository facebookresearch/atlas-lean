/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GlassNetworkCycleMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Tests for cycle maps of Glass networks.

* The three-variable network `cyclicF` (`F₁ = -1` when `ỹ₃ = 1`, `F₂ = -1` when `ỹ₁ = 1`,
  `F₃ = -1` when `ỹ₂ = 1`, each `1` otherwise) is Boolean and satisfies Condition 2; each of the
  six steps of `cyclicSteps` carries the value of `cyclicF` on the orthant it crosses. The cycle
  matrix and covector of the six steps are computed, and on the wall `y₁ = 0` the reduced matrix
  and covector are `[[13, -8], [-8, 5]]` and `(-20, 12)`.
* For that reduced pair, `v = ((1 - √5) / 2, (3 - √5) / 2)` is an eigenvector of the reduced matrix
  with eigenvalue `9 + 4√5 = ((1 + √5) / 2) ^ 6` and a fixed point of its fractional-linear map.
* `passage` for `cyclicF` from `(0, -1, 1)` in the orthant `(-, -, +)`: the passage time is `log 2`
  and the motion ends at `(-1/2, 0, 1)`.
* The two-variable network `planarF` (`F₁ = -1` when `ỹ₂ = 1` and `1` when `ỹ₂ = 0`, `F₂ = 1`
  when `ỹ₁ = 1` and `-1` when `ỹ₁ = 0`) is Boolean and satisfies Condition 2. Along its four steps
  `planarSteps` from the wall `y₁ = 0`, the orbit of `(0, 1)` crosses every wall and is sent to
  `(0, 1/5)`, with total passage time `log 5`; the reduced matrix and covector are `1` and `4`;
  for every `a > 0` the wall map sends `a` to `a / (1 + 4a) < 1/4`; and the only fixed point on
  the span of `1` of the reduced fractional-linear map is `0`.
* A step through the orthant `(+, +)` with focal point `(-1, -1)`, leaving through `y₁ = 0` with
  the alternative exit variable `y₂`: `ExitsFirst` and `RowsNonneg` both hold at `(1, 2)` and both
  fail at `(2, 1)`.
-/

namespace DomainsTest.Biology.Dynamics.GlassNetworkCycleMaps

open Domains.Biology.Dynamics.GlassNetwork Matrix

/-! ### A cyclic three-variable network -/

/-- The interaction function with `F₁ = -1` when `ỹ₃ = 1` and `1` when `ỹ₃ = 0`, `F₂ = -1` when
`ỹ₁ = 1` and `1` when `ỹ₁ = 0`, and `F₃ = -1` when `ỹ₂ = 1` and `1` when `ỹ₂ = 0`. -/
noncomputable def cyclicF (s : Fin 3 → Bool) : Fin 3 → ℝ :=
  ![if s 2 then -1 else 1, if s 0 then -1 else 1, if s 1 then -1 else 1]

example : IsBoolean cyclicF := by
  rw [isBoolean_iff]
  intro s i
  fin_cases i <;> simp only [cyclicF] <;> split_ifs <;> norm_num

example : NoSelfInput cyclicF := by
  rw [noSelfInput_iff]
  intro s i b
  fin_cases i <;> simp [cyclicF]

/-- The six steps of the cycle of `cyclicF` from the wall `y₁ = 0` into the orthant `(-, -, +)`. -/
noncomputable def cyclicSteps : List ((Fin 3 → ℝ) × Fin 3) :=
  [(![-1, 1, 1], 1), (![-1, 1, -1], 2), (![1, 1, -1], 0), (![1, -1, -1], 1), (![1, -1, 1], 2),
    (![-1, -1, 1], 0)]

/-- The focal points of the six steps are the values of `cyclicF` on the orthants `(-, -, +)`,
`(-, +, +)`, `(-, +, -)`, `(+, +, -)`, `(+, -, -)` and `(+, -, +)`. -/
example : cyclicSteps.map Prod.fst =
    [![false, false, true], ![false, true, true], ![false, true, false], ![true, true, false],
      ![true, false, false], ![true, false, true]].map cyclicF := by
  simp only [cyclicSteps, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [cyclicF]

theorem cycleMatrix_cyclicSteps :
    cycleMatrix cyclicSteps = !![0, 0, 0; 5, 13, -8; -3, -8, 5] := by
  have h0 : boundaryMatrix ![-1, 1, 1] 1 = !![1, 1, 0; 0, 0, 0; 0, -1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h1 : boundaryMatrix ![-1, 1, -1] 2 = !![1, 0, -1; 0, 1, 1; 0, 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h2 : boundaryMatrix ![1, 1, -1] 0 = !![0, 0, 0; -1, 1, 0; 1, 0, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h3 : boundaryMatrix ![1, -1, -1] 1 = !![1, 1, 0; 0, 0, 0; 0, -1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h4 : boundaryMatrix ![1, -1, 1] 2 = !![1, 0, -1; 0, 1, 1; 0, 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h5 : boundaryMatrix ![-1, -1, 1] 0 = !![0, 0, 0; -1, 1, 0; 1, 0, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  simp only [cyclicSteps, cycleMatrix_cons, cycleMatrix_nil, h0, h1, h2, h3, h4, h5,
    Matrix.one_mul, Matrix.mul_fin_three]
  norm_num

theorem cycleCovector_cyclicSteps : cycleCovector cyclicSteps = ![-7, -20, 12] := by
  have h0 : boundaryMatrix ![-1, 1, 1] 1 = !![1, 1, 0; 0, 0, 0; 0, -1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h1 : boundaryMatrix ![-1, 1, -1] 2 = !![1, 0, -1; 0, 1, 1; 0, 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h2 : boundaryMatrix ![1, 1, -1] 0 = !![0, 0, 0; -1, 1, 0; 1, 0, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h3 : boundaryMatrix ![1, -1, -1] 1 = !![1, 1, 0; 0, 0, 0; 0, -1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h4 : boundaryMatrix ![1, -1, 1] 2 = !![1, 0, -1; 0, 1, 1; 0, 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have g0 : boundaryCovector ![-1, 1, 1] 1 = ![0, -1, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g1 : boundaryCovector ![-1, 1, -1] 2 = ![0, 0, 1] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g2 : boundaryCovector ![1, 1, -1] 0 = ![-1, 0, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g3 : boundaryCovector ![1, -1, -1] 1 = ![0, 1, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g4 : boundaryCovector ![1, -1, 1] 2 = ![0, 0, -1] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g5 : boundaryCovector ![-1, -1, 1] 0 = ![1, 0, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  simp only [cyclicSteps, cycleCovector_cons, cycleCovector_nil, h0, h1, h2, h3, h4, g0, g1,
    g2, g3, g4, g5, zero_vecMul, add_zero]
  norm_num

/-- On the wall `y₁ = 0` the reduced matrix is `[[13, -8], [-8, 5]]` and the reduced covector is
`(-20, 12)`, in the coordinates `y₂`, `y₃`. -/
example :
    reducedMatrix cyclicSteps 0 ⟨1, by decide⟩ ⟨1, by decide⟩ = 13 ∧
      reducedMatrix cyclicSteps 0 ⟨1, by decide⟩ ⟨2, by decide⟩ = -8 ∧
      reducedMatrix cyclicSteps 0 ⟨2, by decide⟩ ⟨1, by decide⟩ = -8 ∧
      reducedMatrix cyclicSteps 0 ⟨2, by decide⟩ ⟨2, by decide⟩ = 5 ∧
      reducedCovector cyclicSteps 0 ⟨1, by decide⟩ = -20 ∧
      reducedCovector cyclicSteps 0 ⟨2, by decide⟩ = 12 := by
  simp [reducedMatrix_def, reducedCovector_apply, cycleMatrix_cyclicSteps,
    cycleCovector_cyclicSteps]

/-- The point `(0, (1 - √5) / 2, (3 - √5) / 2)` of the wall `y₁ = 0`. -/
noncomputable def goldenPoint : Fin 3 → ℝ :=
  ![0, (1 - √5) / 2, (3 - √5) / 2]

/-- The coordinates `y₂`, `y₃` of `goldenPoint`. -/
noncomputable def goldenWall : {i : Fin 3 // i ≠ 0} → ℝ :=
  fun i => goldenPoint i

theorem extendWall_goldenWall : extendWall 0 goldenWall = goldenPoint := by
  funext i
  by_cases h : i = 0
  · subst h
    simp [extendWall_apply_self, goldenPoint]
  · rw [show i = ((⟨i, h⟩ : {i : Fin 3 // i ≠ 0}) : Fin 3) from rfl, extendWall_apply_val]
    rfl

/-- `goldenWall` is an eigenvector of the reduced matrix with eigenvalue `9 + 4√5`. -/
theorem reducedMatrix_mulVec_goldenWall :
    reducedMatrix cyclicSteps 0 *ᵥ goldenWall = (9 + 4 * √5) • goldenWall := by
  funext i
  rw [reducedMatrix_def, ← mulVec_extendWall, extendWall_goldenWall, cycleMatrix_cyclicSteps]
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact absurd rfl hi
  · simp [goldenWall, goldenPoint, mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  · simp [goldenWall, goldenPoint, mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- `⟨φ, goldenWall⟩ = 8 + 4√5` for the reduced covector `φ`. -/
theorem reducedCovector_dotProduct_goldenWall :
    reducedCovector cyclicSteps 0 ⬝ᵥ goldenWall = 8 + 4 * √5 := by
  rw [reducedCovector_dotProduct, extendWall_goldenWall, cycleCovector_cyclicSteps]
  simp [goldenPoint, dotProduct, Fin.sum_univ_three]
  ring

/-- `goldenWall` is a fixed point of the fractional-linear map of the reduced pair, and
`9 + 4√5 = ((1 + √5) / 2) ^ 6`. -/
example : fracLinear (reducedMatrix cyclicSteps 0) (reducedCovector cyclicSteps 0) goldenWall =
      goldenWall ∧ (9 + 4 * √5 : ℝ) = ((1 + √5) / 2) ^ 6 := by
  have hs : (0 : ℝ) < 9 + 4 * √5 := by positivity
  refine ⟨?_, ?_⟩
  · rw [fracLinear_apply, reducedMatrix_mulVec_goldenWall, reducedCovector_dotProduct_goldenWall,
      smul_smul, show (1 : ℝ) + (8 + 4 * √5) = 9 + 4 * √5 by ring, inv_mul_cancel₀ hs.ne',
      one_smul]
  · linear_combination (-(√5 ^ 4 + 6 * √5 ^ 3 + 20 * √5 ^ 2 + 50 * √5 + 115) / 64 : ℝ) *
      Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- `passage` from `(0, -1, 1)` in the orthant `(-, -, +)` of `cyclicF`: the passage time is
`log 2` and the motion ends at `(-1/2, 0, 1)`. -/
example :
    passageTime (cyclicF ![false, false, true]) ![0, -1, 1] 1 = Real.log 2 ∧
      orthantFlow (cyclicF ![false, false, true]) ![0, -1, 1]
          (passageTime (cyclicF ![false, false, true]) ![0, -1, 1] 1) = ![-1 / 2, 0, 1] := by
  have hB : IsBoolean cyclicF := by
    rw [isBoolean_iff]
    intro s i
    fin_cases i <;> simp only [cyclicF] <;> split_ifs <;> norm_num
  have h := passage (s := ![false, false, true]) (y := ![0, -1, 1]) (j := 1) hB.inputsNonzero
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [cyclicF])
    (by norm_num [cyclicF])
    (by intro i; fin_cases i <;> norm_num [cyclicF])
  refine ⟨?_, ?_⟩
  · rw [passageTime_def]
    norm_num [cyclicF]
  · rw [h.2.2]
    funext i
    fin_cases i <;> norm_num [boundaryMap_apply, cyclicF]

/-! ### A two-variable network -/

/-- The interaction function with `F₁ = -1` when `ỹ₂ = 1` and `1` when `ỹ₂ = 0`, and `F₂ = 1`
when `ỹ₁ = 1` and `-1` when `ỹ₁ = 0`. -/
noncomputable def planarF (s : Fin 2 → Bool) : Fin 2 → ℝ :=
  ![if s 1 then -1 else 1, if s 0 then 1 else -1]

example : IsBoolean planarF := by
  rw [isBoolean_iff]
  intro s i
  fin_cases i <;> simp only [planarF] <;> split_ifs <;> norm_num

example : NoSelfInput planarF := by
  rw [noSelfInput_iff]
  intro s i b
  fin_cases i <;> simp [planarF]

/-- The four steps of the cycle of `planarF` from the wall `y₁ = 0` into the orthant `(-, +)`. -/
noncomputable def planarSteps : List ((Fin 2 → ℝ) × Fin 2) :=
  [(![-1, -1], 1), (![1, -1], 0), (![1, 1], 1), (![-1, 1], 0)]

/-- The focal points of the four steps are the values of `planarF` on the orthants `(-, +)`,
`(-, -)`, `(+, -)` and `(+, +)`. -/
example : planarSteps.map Prod.fst =
    [![false, true], ![false, false], ![true, false], ![true, true]].map planarF := by
  simp only [planarSteps, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [planarF]

/-- The point `1` of the coordinate `y₂` of the wall `y₁ = 0`. -/
noncomputable def planarOne : {i : Fin 2 // i ≠ 0} → ℝ :=
  fun _ => 1

theorem extendWall_planarOne : extendWall 0 planarOne = ![0, 1] := by
  funext i
  fin_cases i
  · simp [extendWall_apply_self]
  · exact extendWall_apply_val 0 planarOne ⟨1, by decide⟩

/-- The orbit of `(0, 1)` under the boundary maps of `planarSteps` crosses every wall, and
`cycleMap planarSteps` sends `(0, 1)` to `(0, 1/5)`. -/
theorem crossesWalls_planarOne :
    CrossesWalls planarSteps (extendWall 0 planarOne) ∧
      cycleMap planarSteps (extendWall 0 planarOne) = ![0, 1 / 5] := by
  have e1 : boundaryMap ![-1, -1] 1 ![0, 1] = ![-1 / 2, 0] := by
    funext i; fin_cases i <;> norm_num [boundaryMap_apply]
  have e2 : boundaryMap ![1, -1] 0 ![-1 / 2, 0] = ![0, -1 / 3] := by
    funext i; fin_cases i <;> norm_num [boundaryMap_apply]
  have e3 : boundaryMap ![1, 1] 1 ![0, -1 / 3] = ![1 / 4, 0] := by
    funext i; fin_cases i <;> norm_num [boundaryMap_apply]
  have e4 : boundaryMap ![-1, 1] 0 ![1 / 4, 0] = ![0, 1 / 5] := by
    funext i; fin_cases i <;> norm_num [boundaryMap_apply]
  rw [extendWall_planarOne]
  refine ⟨?_, ?_⟩
  · simp only [planarSteps, crossesWalls_cons, e1, e2, e3, e4]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, crossesWalls_nil _⟩
  · simp only [planarSteps, cycleMap_cons, cycleMap_nil, e1, e2, e3, e4]

theorem cycleMatrix_planarSteps : cycleMatrix planarSteps = !![0, 0; -1, 1] := by
  have h0 : boundaryMatrix ![-1, -1] 1 = !![1, -1; 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h1 : boundaryMatrix ![1, -1] 0 = !![0, 0; 1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h2 : boundaryMatrix ![1, 1] 1 = !![1, -1; 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h3 : boundaryMatrix ![-1, 1] 0 = !![0, 0; 1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  simp only [planarSteps, cycleMatrix_cons, cycleMatrix_nil, h0, h1, h2, h3, Matrix.one_mul,
    Matrix.mul_fin_two]
  norm_num

theorem cycleCovector_planarSteps : cycleCovector planarSteps = ![-3, 4] := by
  have h0 : boundaryMatrix ![-1, -1] 1 = !![1, -1; 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h1 : boundaryMatrix ![1, -1] 0 = !![0, 0; 1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have h2 : boundaryMatrix ![1, 1] 1 = !![1, -1; 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [boundaryMatrix_apply]
  have g0 : boundaryCovector ![-1, -1] 1 = ![0, 1] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g1 : boundaryCovector ![1, -1] 0 = ![-1, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g2 : boundaryCovector ![1, 1] 1 = ![0, -1] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  have g3 : boundaryCovector ![-1, 1] 0 = ![1, 0] := by
    funext i; fin_cases i <;> simp [boundaryCovector_apply]
  simp only [planarSteps, cycleCovector_cons, cycleCovector_nil, h0, h1, h2, g0, g1, g2, g3,
    zero_vecMul, add_zero]
  norm_num

/-- The reduced matrix is `1` and the reduced covector is `4`. -/
theorem reduced_planarSteps :
    reducedMatrix planarSteps 0 ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 ∧
      reducedCovector planarSteps 0 ⟨1, by decide⟩ = 4 := by
  simp [reducedMatrix_def, reducedCovector_apply, cycleMatrix_planarSteps,
    cycleCovector_planarSteps]

/-- The passage times along the orbit of `(0, 1)` add up to `log 5`. -/
example : cycleTime planarSteps (extendWall 0 planarOne) = Real.log 5 := by
  rw [cycleTime_eq_log crossesWalls_planarOne.1, extendWall_planarOne, cycleCovector_planarSteps]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- For every `a > 0` the wall map `wallMap planarSteps 0` sends `a` to `a / (1 + 4a)`, which is
below `1/4`. -/
example (a : ℝ) (ha : 0 < a) :
    wallMap planarSteps 0 (a • planarOne) = (a / (1 + 4 * a)) • planarOne ∧
      a / (1 + 4 * a) < 1 / 4 := by
  have hcross : CrossesWalls planarSteps (extendWall 0 (a • planarOne)) := by
    rw [extendWall_smul]
    exact (crossesWalls_planarOne.1.smul ha).1
  refine ⟨?_, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  have hφ : reducedCovector planarSteps 0 ⬝ᵥ planarOne = 4 := by
    rw [reducedCovector_dotProduct, extendWall_planarOne, cycleCovector_planarSteps]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hA : ∀ i, (reducedMatrix planarSteps 0 *ᵥ planarOne) i = 1 := by
    intro i
    rw [reducedMatrix_def, ← mulVec_extendWall, extendWall_planarOne, cycleMatrix_planarSteps]
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact absurd rfl hi
    · norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  rw [wallMap_eq_fracLinear hcross, fracLinear_smul]
  funext i
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact absurd rfl hi
  · simp only [Pi.smul_apply, smul_eq_mul, hφ, hA _, planarOne]
    ring

/-- The only fixed point of the reduced fractional-linear map on the span of `1` is `0`
(eigenvalue `1`). -/
example (w : {i : Fin 2 // i ≠ 0} → ℝ) (hw : w ∈ Submodule.span ℝ {planarOne})
    (hfix : fracLinear (reducedMatrix planarSteps 0) (reducedCovector planarSteps 0) w = w) :
    w = 0 := by
  refine eq_zero_of_eigenvalue_one (L := planarSteps) (by simp [planarSteps])
    crossesWalls_planarOne.1 ⟨?_, ?_⟩ hw hfix
  · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, one_smul]
    funext i
    rw [reducedMatrix_def, ← mulVec_extendWall, extendWall_planarOne, cycleMatrix_planarSteps]
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact absurd rfl hi
    · norm_num [mulVec, dotProduct, Fin.sum_univ_two, planarOne]
  · intro h
    have := congr_fun h ⟨1, by decide⟩
    simp [planarOne] at this

/-! ### A branching orthant -/

/-- One step in the orthant `(+, +)` with focal point `(-1, -1)`, through the wall `y₁ = 0`, with
the alternative exit variable `y₂`. -/
noncomputable def branchStep : List (((Fin 2 → ℝ) × Fin 2) × Finset (Fin 2)) :=
  [((![-1, -1], 0), {1})]

/-- `ExitsFirst branchStep` and `RowsNonneg branchStep 1` both hold at `(1, 2)`, where
`y₂ / f₂ = -2 ≤ y₁ / f₁ = -1`, and both fail at `(2, 1)`. -/
example :
    (ExitsFirst branchStep ![1, 2] ∧ RowsNonneg branchStep 1 ![1, 2]) ∧
      ¬ ExitsFirst branchStep ![2, 1] ∧ ¬ RowsNonneg branchStep 1 ![2, 1] := by
  have hA : ∀ q ∈ branchStep, ∀ i ∈ q.2, q.1.1 i ≠ 0 := by
    simp [branchStep]
  have h12 : CrossesWalls (branchStep.map Prod.fst) ![1, 2] := by
    simp only [branchStep, List.map_cons, List.map_nil, crossesWalls_cons]
    exact ⟨by norm_num, crossesWalls_nil _⟩
  have h21 : CrossesWalls (branchStep.map Prod.fst) ![2, 1] := by
    simp only [branchStep, List.map_cons, List.map_nil, crossesWalls_cons]
    exact ⟨by norm_num, crossesWalls_nil _⟩
  have e12 : ExitsFirst branchStep ![1, 2] := by
    rw [branchStep, exitsFirst_cons]
    exact ⟨by norm_num, exitsFirst_nil _⟩
  have e21 : ¬ ExitsFirst branchStep ![2, 1] := by
    rw [branchStep, exitsFirst_cons]
    norm_num
  exact ⟨⟨e12, (exitsFirst_iff_rowsNonneg hA h12).1 e12⟩, e21,
    fun h => e21 ((exitsFirst_iff_rowsNonneg hA h21).2 h)⟩

end DomainsTest.Biology.Dynamics.GlassNetworkCycleMaps
