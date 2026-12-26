/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.IntervalBoundPropagationSoundness

/-!
# Soundness of interval bound propagation: tests

* The order on `EuclideanSpace ℝ (Fin n)`, used for the input box, compares coordinates.
* A network with two affine layers of width `2` and the ReLU after the first, on the input box
  `[-1, 1] × [0, 2]`. Interval bound propagation gives the upper endpoints `1` and `3` after the
  hidden layer and the lower endpoints `0` and `-1` for the two outputs. By
  `interval_bound_propagation_sound`, at every input of the box the hidden outputs are at most `1`
  and `3`, and the outputs are at least `0` and `-1`. At the corner `(-1, 2)` the first output
  equals its lower endpoint.
* The activation must be nondecreasing: with `z ↦ -z` after the hidden layer of a network of
  width `1`, the general construction `intervalBoundPropagation` gives the hidden lower endpoint
  `0` on the input interval `[0, 1]`, while the hidden output at the input `1` is `-1`.
-/

namespace CSLibExtTest.MachineLearning.Robustness.IntervalBoundPropagationSoundness

open Cslib.MachineLearning.IntervalBoundPropagation
open Cslib.MachineLearning.Backpropagation (Net)

/-! ### The order on vectors -/

/-- The order on `EuclideanSpace ℝ (Fin n)` compares coordinates. -/
example {n : ℕ} (l x : EuclideanSpace ℝ (Fin n)) : l ≤ x ↔ ∀ i, l i ≤ x i := Iff.rfl

/-! ### A two-layer ReLU network -/

-- The weights and biases of the two layers, indexed by every natural number (layers from the
-- third on repeat the second; they are never used).
private def weightsAt (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then !![1, -1; 2, 1] else !![1, 1; -1, 2]

private noncomputable def biasAt (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then WithLp.toLp 2 ![0, -1] else WithLp.toLp 2 ![0, 0]

private noncomputable def reluNet : Net (fun _ => 2) :=
  ⟨fun k y => WithLp.toLp 2 fun i =>
    if k + 1 < 2 then max ((weightsAt k).mulVec y i + biasAt k i) 0
    else (weightsAt k).mulVec y i + biasAt k i⟩

-- The input box `[-1, 1] × [0, 2]`.
local notation "boxLow" => (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))

local notation "boxUp" => (WithLp.toLp 2 ![1, 2] : EuclideanSpace ℝ (Fin 2))

private theorem boxLow_le_boxUp : boxLow ≤ boxUp := fun i => by fin_cases i <;> norm_num

-- The endpoints that interval bound propagation computes for `reluNet` on the box.
local notation "reluBounds" =>
  (interval_bound_propagation 2 reluNet (fun k => weightsAt k) (fun k => biasAt k)
    (fun z : ℝ => max z 0) posPart_mono (fun _ _ _ => rfl) boxLow boxUp boxLow_le_boxUp)

/-- The upper endpoints after the hidden layer are `1` and `3`, and the lower endpoints of the two
outputs are `0` and `-1`. -/
private theorem reluBounds_values :
    (reluBounds.1.upper 1 0 = 1 ∧ reluBounds.1.upper 1 1 = 3) ∧
      reluBounds.1.preLower 1 0 = 0 ∧ reluBounds.1.preLower 1 1 = -1 := by
  have spec := reluBounds.2
  set s := reluBounds.1 with hs_def
  obtain ⟨h0, h1, hs⟩ := spec
  -- the positive and negative parts of the two weight matrices
  have hW₀ : positiveWeights (weightsAt 0) = !![1, 0; 2, 1] ∧
      negativeWeights (weightsAt 0) = !![0, -1; 0, 0] := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [positiveWeights, negativeWeights, weightsAt]
  have hW₁ : positiveWeights (weightsAt 1) = !![1, 1; 0, 2] ∧
      negativeWeights (weightsAt 1) = !![0, 0; -1, 0] := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [positiveWeights, negativeWeights, weightsAt]
  -- the hidden layer
  have hl : ∀ i, s.lower 1 i = max (s.preLower 0 i) 0 := fun i => by
    simpa using (hs 0 i).2.2.2.2.1
  have hu : ∀ i, s.upper 1 i = max (s.preUpper 0 i) 0 := fun i => by
    simpa using (hs 0 i).2.2.2.2.2
  have hzl : ∀ i, s.preLower 0 i = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec boxLow i +
      (!![0, -1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec boxUp i + biasAt 0 i := fun i => by
    rw [(hs 0 i).1]
    simp only [Fin.castSucc_zero, h0, h1, Fin.val_zero]
    rw [hW₀.1, hW₀.2]
  have hzu : ∀ i, s.preUpper 0 i = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec boxUp i +
      (!![0, -1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec boxLow i + biasAt 0 i := fun i => by
    rw [(hs 0 i).2.1]
    simp only [Fin.castSucc_zero, h0, h1, Fin.val_zero]
    rw [hW₀.1, hW₀.2]
  have hzl0 : s.preLower 0 0 = -3 := by
    rw [hzl]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasAt]
  have hzl1 : s.preLower 0 1 = -3 := by
    rw [hzl]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasAt]
  have hzu0 : s.preUpper 0 0 = 1 := by
    rw [hzu]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasAt]
  have hzu1 : s.preUpper 0 1 = 3 := by
    rw [hzu]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, biasAt]
  -- the output layer
  have hout (i : Fin 2) : s.preLower 1 i =
      (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (s.lower 1) i +
        (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (s.upper 1) i + biasAt 1 i := by
    rw [(hs 1 i).1]
    simp only [Fin.castSucc_one, Fin.val_one]
    rw [hW₁.1, hW₁.2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hu, hzu0]
    norm_num
  · rw [hu, hzu1]
    norm_num
  · rw [hout]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hl, hzl0, hzl1, biasAt]
  · rw [hout]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hl, hu, hzl1, hzu0, biasAt]

/-- At every input of the box, the hidden outputs are at most `1` and `3`. -/
example (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Set.Icc boxLow boxUp) :
    reluNet.forward 1 x 0 ≤ 1 ∧ reluNet.forward 1 x 1 ≤ 3 := by
  have h := (interval_bound_propagation_sound 2 reluNet (fun k => weightsAt k)
    (fun k => biasAt k) (fun z : ℝ => max z 0) posPart_mono (fun _ _ _ => rfl) boxLow boxUp
    boxLow_le_boxUp x hx).2 1 (by decide) (by decide)
  obtain ⟨⟨hup₀, hup₁⟩, -⟩ := reluBounds_values
  exact ⟨hup₀ ▸ (h 0).2, hup₁ ▸ (h 1).2⟩

/-- At every input of the box, the first output is at least `0` and the second at least `-1`. -/
example (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Set.Icc boxLow boxUp) :
    0 ≤ reluNet.forward 2 x 0 ∧ -1 ≤ reluNet.forward 2 x 1 := by
  have h := (interval_bound_propagation_sound 2 reluNet (fun k => weightsAt k)
    (fun k => biasAt k) (fun z : ℝ => max z 0) posPart_mono (fun _ _ _ => rfl) boxLow boxUp
    boxLow_le_boxUp x hx).1 1
  obtain ⟨-, hlow₀, hlow₁⟩ := reluBounds_values
  exact ⟨hlow₀ ▸ (h 0).1, hlow₁ ▸ (h 1).1⟩

/-- At the corner `(-1, 2)` of the box, the first output equals its lower endpoint `0`. -/
example : reluNet.forward 2 (WithLp.toLp 2 ![-1, 2]) 0 = reluBounds.1.preLower 1 0 := by
  rw [reluBounds_values.2.1]
  norm_num [Net.forward, reluNet, weightsAt, biasAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### A decreasing activation -/

-- One hidden layer of width `1` with weight `1`, bias `0` and the activation `z ↦ -z`, followed
-- by the identity layer.
private noncomputable def negNet : Net (fun _ => 1) :=
  ⟨fun k y => WithLp.toLp 2 fun i => if k + 1 < 2 then -y i else y i⟩

-- The endpoints of the general construction for these layers on the input interval `[0, 1]`.
local notation "negBounds" =>
  (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1]) (fun _ => WithLp.toLp 2 ![0])
    (fun z : ℝ => -z) (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![1]))

/-- The layers of `negNet` are those the construction describes. -/
example (k : Fin 2) (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    negNet.layer k y i = if k.val + 1 < 2 then -((!![1] : Matrix (Fin 1) (Fin 1) ℝ).mulVec y i +
      (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) i)
      else (!![1] : Matrix (Fin 1) (Fin 1) ℝ).mulVec y i +
        (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) i := by
  fin_cases i
  simp [negNet, Matrix.mulVec, dotProduct]

/-- Without monotonicity the enclosure fails: the input `1` lies in `[0, 1]`, but the hidden output
`-1` lies below the hidden lower endpoint `0`. -/
example : negNet.forward 1 (WithLp.toLp 2 ![1]) 0 < negBounds.1.lower 1 0 := by
  obtain ⟨h0, h1, hs⟩ := negBounds.2
  have hlow := (hs 0 0).2.2.2.2.1
  have hpre := (hs 0 0).1
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero, zero_add, Nat.one_lt_ofNat,
    ite_true, h0, h1] at hlow hpre
  rw [hlow, hpre]
  norm_num [Net.forward, negNet, positiveWeights, negativeWeights, Matrix.mulVec, dotProduct]

end CSLibExtTest.MachineLearning.Robustness.IntervalBoundPropagationSoundness
