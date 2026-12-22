/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DepthSeparationConstruction
import CSLibExt.MachineLearning.Robustness.IntervalBoundPropagation

/-!
# Interval bound propagation tests

The tests read the endpoints off the specification of `intervalBoundPropagation`, on layers of
width `1` and the input interval `[-1, 3]`.

* One affine layer with weight `-2` and bias `1`: the endpoints after the layer are `-5` and `3`,
  with no activation applied after the last layer (the ReLU would have turned `-5` into `0`).
* Two affine layers with weights `1` and biases `0` and the ReLU after the hidden layer: the lower
  endpoint after the hidden layer is `0`.
* The general construction takes inputs that `interval_bound_propagation` does not: with the
  decreasing function `z ↦ -z` after the hidden layer the endpoints after it are `1` and `-3`, and
  from the reversed input endpoints `3` and `-1` one layer with weight `1` and bias `0` gives `3`
  and `-1`.
* With no layer, the bounds are the input endpoints.
* `interval_bound_propagation` is `intervalBoundPropagation` for every network.
-/

namespace CSLibExtTest.MachineLearning.Robustness.IntervalBoundPropagation

open Cslib.MachineLearning.IntervalBoundPropagation
open Cslib.MachineLearning.Backpropagation (Net)
open Cslib.MachineLearning.DepthSeparation (relu)

-- The input endpoints `-1` and `3` of width `1`.
private noncomputable def lowIn : EuclideanSpace ℝ (Fin ((fun _ : ℕ => 1) 0)) := WithLp.toLp 2 ![-1]

private noncomputable def upIn : EuclideanSpace ℝ (Fin ((fun _ : ℕ => 1) 0)) := WithLp.toLp 2 ![3]

/-- One layer with weight `-2` and bias `1`: the lower endpoint after it is `-5`, with no
activation after the last layer. -/
example : (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![-2])
    (fun _ => WithLp.toLp 2 ![1]) relu lowIn upIn).1.lower 1 0 = -5 := by
  obtain ⟨h0, h1, h⟩ := (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![-2])
    (fun _ => WithLp.toLp 2 ![1]) relu lowIn upIn).2
  obtain ⟨hpre, -, -, -, hlow, -⟩ := h 0 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add, lt_self_iff_false,
    ite_false] at hpre hlow
  rw [hlow, hpre, h0, h1]
  simp [positiveWeights, negativeWeights, Matrix.mulVec, dotProduct, lowIn, upIn]
  norm_num

/-- One layer with weight `-2` and bias `1`: the upper endpoint after it is `3`. -/
example : (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![-2])
    (fun _ => WithLp.toLp 2 ![1]) relu lowIn upIn).1.upper 1 0 = 3 := by
  obtain ⟨h0, h1, h⟩ := (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![-2])
    (fun _ => WithLp.toLp 2 ![1]) relu lowIn upIn).2
  obtain ⟨-, hpre, -, -, -, hup⟩ := h 0 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add, lt_self_iff_false,
    ite_false] at hpre hup
  rw [hup, hpre, h0, h1]
  simp [positiveWeights, negativeWeights, Matrix.mulVec, dotProduct, lowIn, upIn]
  norm_num

/-- Two layers with weights `1` and biases `0`: the ReLU turns the lower endpoint `-1` of the
hidden pre-activation into `0`. -/
example : (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1])
    (fun _ => WithLp.toLp 2 ![0]) relu lowIn upIn).1.lower 1 0 = 0 := by
  obtain ⟨h0, h1, h⟩ := (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1])
    (fun _ => WithLp.toLp 2 ![0]) relu lowIn upIn).2
  obtain ⟨hpre, -, -, -, hlow, -⟩ := h 0 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add,
    Nat.one_lt_ofNat, ite_true] at hpre hlow
  rw [hlow, hpre, h0, h1]
  simp [relu, positiveWeights, negativeWeights, Matrix.mulVec, dotProduct, lowIn, upIn]

/-- The general construction takes a decreasing function: with `z ↦ -z` after the hidden layer,
the lower endpoint after it is `1` and the upper endpoint is `-3`, so they are not ordered. -/
example : (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1])
      (fun _ => WithLp.toLp 2 ![0]) (fun z => -z) lowIn upIn).1.lower 1 0 = 1 ∧
    (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1])
      (fun _ => WithLp.toLp 2 ![0]) (fun z => -z) lowIn upIn).1.upper 1 0 = -3 := by
  obtain ⟨h0, h1, h⟩ := (intervalBoundPropagation (d := fun _ => 1) 2 (fun _ => !![1])
    (fun _ => WithLp.toLp 2 ![0]) (fun z => -z) lowIn upIn).2
  obtain ⟨hpl, hpu, -, -, hlow, hup⟩ := h 0 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add,
    Nat.one_lt_ofNat, ite_true] at hpl hpu hlow hup
  rw [hlow, hup, hpl, hpu, h0, h1]
  constructor <;> simp [positiveWeights, negativeWeights, Matrix.mulVec, dotProduct, lowIn, upIn]

/-- The general construction takes reversed input endpoints: from `3` and `-1`, one layer with
weight `1` and bias `0` gives the endpoints `3` and `-1`. -/
example : (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![1])
      (fun _ => WithLp.toLp 2 ![0]) relu upIn lowIn).1.lower 1 0 = 3 ∧
    (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![1])
      (fun _ => WithLp.toLp 2 ![0]) relu upIn lowIn).1.upper 1 0 = -1 := by
  obtain ⟨h0, h1, h⟩ := (intervalBoundPropagation (d := fun _ => 1) 1 (fun _ => !![1])
    (fun _ => WithLp.toLp 2 ![0]) relu upIn lowIn).2
  obtain ⟨hpl, hpu, -, -, hlow, hup⟩ := h 0 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, zero_add, lt_self_iff_false,
    ite_false] at hpl hpu hlow hup
  rw [hlow, hup, hpl, hpu, h0, h1]
  constructor <;> simp [positiveWeights, negativeWeights, Matrix.mulVec, dotProduct, lowIn, upIn]

/-- With no layer, the bounds are the input endpoints. -/
example : (intervalBoundPropagation (d := fun _ => 1) 0 (fun k => k.elim0) (fun k => k.elim0)
      relu lowIn upIn).1.lower 0 = lowIn ∧
    (intervalBoundPropagation (d := fun _ => 1) 0 (fun k => k.elim0) (fun k => k.elim0)
      relu lowIn upIn).1.upper 0 = upIn :=
  ⟨(intervalBoundPropagation (d := fun _ => 1) 0 (fun k => k.elim0) (fun k => k.elim0)
      relu lowIn upIn).2.1,
    (intervalBoundPropagation (d := fun _ => 1) 0 (fun k => k.elim0) (fun k => k.elim0)
      relu lowIn upIn).2.2.1⟩

/-- The construction for a network is the general construction. -/
example {d : ℕ → ℕ} (L : ℕ) (N : Net d)
    (W : (k : Fin L) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : Fin L) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hN : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
      N.layer k x i = if k.val + 1 < L then φ ((W k).mulVec x i + b k i)
        else (W k).mulVec x i + b k i)
    (l₀ u₀ : EuclideanSpace ℝ (Fin (d 0))) (h₀ : l₀ ≤ u₀) :
    interval_bound_propagation L N W b φ hφ hN l₀ u₀ h₀ =
      intervalBoundPropagation L W b φ l₀ u₀ :=
  rfl

end CSLibExtTest.MachineLearning.Robustness.IntervalBoundPropagation
