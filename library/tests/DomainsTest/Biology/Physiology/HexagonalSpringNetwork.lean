/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.HexagonalSpringNetwork

/-! # Both material laws give a nonempty mesh and a single contraction step. -/

open WantedExt.Biology.HexagonalSpringNetworkWanted

example (nl : Bool) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let m := (hexagonal_spring_network_model nl ε δ hε hδ).val
    m.nodeCount = 54 ∧ m.springCount = 72 ∧ m.cellCount = 19 ∧
      m.wallCount = 6 ∧ m.steps = 1 ∧ m.D = 12 ∧ m.L = 252 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : (hexagonal_spring_network_model true 1 1 (by norm_num) (by norm_num)).val.force
    (0 : Fin 72) 1 = 27 := by
  change Mesh.law true 0 1 = 27
  norm_num [Mesh.law, Mesh.coeff]

example : (hexagonal_spring_network_model false 1 1 (by norm_num) (by norm_num)).val.force
    (0 : Fin 72) 1 = 26 := by
  change Mesh.law false 0 1 = 26
  norm_num [Mesh.law, Mesh.coeff]
