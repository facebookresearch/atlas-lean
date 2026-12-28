/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworkControlSystems

@[expose] public section

/-!
# Tests for neural-network control systems
-/

set_option autoImplicit false

open Cslib.MachineLearning.Backpropagation Cslib.MachineLearning.NeuralNetworkControl

namespace CSLibExtTest.MachineLearning.NeuralNetworkControlSystems

/-- A rectified linear unit with weight `1` and bias `0` sends `-3` to `0`. -/
example : (⟨fun _ => 1, 0, .relu⟩ : Neuron 1).apply (WithLp.toLp 2 fun _ => -3) = 0 := by
  norm_num [Neuron.apply, Activation.apply, Cslib.MachineLearning.DepthSeparation.relu]

/-- An identity neuron is affine: weights `2, -1` and bias `1/2` send `(1, 4)` to `-3/2`. -/
example :
    (⟨![2, -1], 1 / 2, .identity⟩ : Neuron 2).apply (WithLp.toLp 2 ![1, 4]) = -3 / 2 := by
  norm_num [Neuron.apply, Activation.apply, Fin.sum_univ_two]

/-- Two layers of width `2` computing `(x, y) ↦ (|x|, 0)`: a hidden layer of the rectified
linear units of `x` and `-x`, then identity neurons adding them and returning `0`. -/
def absNet : DNN (fun _ => 2) 2 where
  layer := ![![⟨![1, 0], 0, .relu⟩, ⟨![-1, 0], 0, .relu⟩],
    ![⟨![1, 1], 0, .identity⟩, ⟨![0, 0], 0, .identity⟩]]

/-- The network sends `(-3, 5)` to `(3, 0)`. -/
example : absNet.apply (WithLp.toLp 2 ![-3, 5]) = WithLp.toLp 2 ![3, 0] := by
  ext j
  fin_cases j <;>
    norm_num [DNN.apply, Net.forward, absNet, Layer.apply, Neuron.apply, Activation.apply,
      Cslib.MachineLearning.DepthSeparation.relu, Fin.sum_univ_two]

/-- A network with no layers computes the identity. -/
example {d : ℕ → ℕ} (N : DNN d 0) : N.apply = id := rfl

/-- With the plant `f(x, u) = u`, one iteration is the network itself. -/
example (N : DNN (fun _ => 1) 1) (x : EuclideanSpace ℝ (Fin 1)) :
    (⟨fun z => (EuclideanSpace.finAddEquivProd z).2, N⟩ : NNCS (fun _ => 1) 1).step x =
      N.apply x := by
  simp [NNCS.step]

/-- The empty set of constraints gives the whole space. -/
example (n : ℕ) : polyhedron (∅ : Finset ((Fin n → ℚ) × ℚ)) = Set.univ := by
  simp [polyhedron]

/-- A counter: the network `x ↦ x + 1` and the plant `f(x, u) = u`. -/
noncomputable def counter : NNCS (fun _ => 1) 1 where
  plant z := (EuclideanSpace.finAddEquivProd z).2
  controller := ⟨fun _ => ![⟨![1], 1, .identity⟩]⟩

/-- One iteration of the counter adds `1`. -/
theorem counter_step (x : EuclideanSpace ℝ (Fin 1)) :
    counter.step x = WithLp.toLp 2 fun _ => x 0 + 1 := by
  ext j
  fin_cases j
  simp [NNCS.step, counter, DNN.apply, Net.forward, Layer.apply, Neuron.apply,
    Activation.apply]

/-- From the initial polyhedron `{0}` the counter reaches the target `{x ≥ 3}`, after three
iterations. -/
example : counter.Reachable {(![1], 0), (![-1], 0)} {(![-1], -3)} := by
  refine ⟨WithLp.toLp 2 fun _ => 0, ?_, 3, ?_⟩
  · simp [polyhedron]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, counter_step]
    simp [polyhedron]
    norm_num

/-- Zero iterations are allowed: meeting polyhedra give a yes-instance. -/
example (S : NNCS (fun _ => 1) 1) :
    S.Reachable {(![1], 0), (![-1], 0)} {(![1], 0)} :=
  S.reachable_of_nonempty_inter ⟨WithLp.toLp 2 fun _ => 0, by simp [polyhedron]⟩

end CSLibExtTest.MachineLearning.NeuralNetworkControlSystems
