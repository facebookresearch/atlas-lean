/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.NeuralNetworks.YarotskyArchitecture

/-! # Tests for Yarotsky's feedforward ReLU architectures

The examples check, for every architecture, that a first-layer unit has the value of its input
coordinate, that the network function is the affine expression of the output unit, with no
rectification, that hidden units have nonnegative values and that the weight count is at least
`1`. They also build the architecture with one input connected to the output unit
and compute its network function `x ↦ b + w x`.
-/

namespace CSLibExtTest.MachineLearning.NeuralNetworks.YarotskyArchitecture

open Cslib.MachineLearning Cslib.MachineLearning.ReLUArchitecture

variable {d : ℕ} (A : ReLUArchitecture d) (W : A.Weights) (x : Fin d → ℝ)

-- A first-layer unit has the value of its input coordinate.
example (u : A.Node) (hu : u.1.val = 0) : A.unitValue W x u = x (A.inputIndex u hu) := by
  rw [unitValue_eq, dite_eq_left_of_eq_true (eq_true hu)]

-- The network function is the affine expression of the output unit, with no rectification.
open Classical in
example : A.eval W x = W.bias A.outputUnit +
    ∑ v : {v : A.Node // A.edge A.outputUnit v}, W.weight A.outputUnit v * A.unitValue W x v.1 := by
  have h2 := A.two_le_depth
  have hne : A.outputUnit.1.val ≠ 0 := by rw [outputUnit_fst]; omega
  rw [eval_eq, unitValue_eq, dite_eq_right_of_eq_false (eq_false hne),
    ite_eq_left_of_eq_true _ _ (eq_true (outputUnit_fst A))]

-- A hidden unit, outside the first and the last layer, has a nonnegative value.
example (u : A.Node) (h0 : u.1.val ≠ 0) (hl : u.1.val ≠ A.depth - 1) : 0 ≤ A.unitValue W x u := by
  rw [unitValue_eq, dite_eq_right_of_eq_false (eq_false h0),
    ite_eq_right_of_eq_false _ _ (eq_false hl)]
  exact le_max_right _ _

-- The output unit is a computation unit, so the weight count is at least `1`.
example : 1 ≤ A.weightCount := by
  have h2 := A.two_le_depth
  have hmem : A.outputUnit ∈ A.computationUnits := by
    rw [mem_computationUnits, outputUnit_fst]
    omega
  rw [weightCount_eq]
  have := Finset.card_pos.2 ⟨_, hmem⟩
  omega

-- One input connected to the output unit: two layers of one unit each.
private def linearArch : ReLUArchitecture 1 where
  depth := 2
  width := fun _ ↦ 1
  two_le_depth := le_rfl
  width_first := rfl
  width_last := rfl
  edge u v := u.1 = 1 ∧ v.1 = 0
  layer_lt_of_edge := by
    rintro u v ⟨hu, hv⟩
    rw [hu, hv]
    decide

private def inputUnit : linearArch.Node :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

-- Its network function is `x ↦ b + w x`, with `b` the bias of the output unit and `w` the weight
-- of the connection.
open Classical in
example (W : linearArch.Weights) (x : Fin 1 → ℝ) :
    linearArch.eval W x =
      W.bias linearArch.outputUnit + W.weight linearArch.outputUnit inputUnit * x 0 := by
  have hout : linearArch.outputUnit.1.val ≠ 0 := by
    rw [outputUnit_fst]
    decide
  have hedge : linearArch.edge linearArch.outputUnit inputUnit :=
    ⟨Fin.ext (by rw [outputUnit_fst]; rfl), rfl⟩
  have huniq : ∀ v : {v : linearArch.Node // linearArch.edge linearArch.outputUnit v},
      v = ⟨inputUnit, hedge⟩ := by
    rintro ⟨⟨l, k⟩, -, hv⟩
    simp only at hv
    subst hv
    have hk : k.val = 0 := by
      have : k.val < 1 := k.isLt
      omega
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
  rw [eval_eq, unitValue_eq, dite_eq_right_of_eq_false (eq_false hout),
    ite_eq_left_of_eq_true _ _ (eq_true (outputUnit_fst linearArch)),
    Fintype.sum_eq_single ⟨inputUnit, hedge⟩ fun v hv ↦ absurd (huniq v) hv, unitValue_eq,
    dite_eq_left_of_eq_true (eq_true (show inputUnit.1.val = 0 from rfl))]
  have hi : linearArch.inputIndex inputUnit rfl = 0 :=
    Fin.ext ((inputIndex_val linearArch inputUnit rfl).trans rfl)
  show W.bias _ + W.weight _ inputUnit * x (linearArch.inputIndex inputUnit _) = _
  rw [hi]

end CSLibExtTest.MachineLearning.NeuralNetworks.YarotskyArchitecture
