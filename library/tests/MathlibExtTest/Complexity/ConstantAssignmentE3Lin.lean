/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConstantAssignmentE3Lin

open MathlibExt.Complexity.ParityConstraints Finset
open scoped BigOperators

-- For an odd number of equations the majority assignment satisfies strictly more than half.
example {I V : Type*} [Fintype I] (scope : I → Fin 3 → V) (rhs : I → Bool)
    (odd : ∃ t, Fintype.card I = 2 * t + 1) :
    let b := decide ((univ.filter (fun i => rhs i = false)).card ≤
      (univ.filter (fun i => rhs i = true)).card)
    Fintype.card I < 2 * (univ.filter (fun i : I =>
      let v := fun _ : V => b
      ((v (scope i 0) ^^ v (scope i 1)) ^^ v (scope i 2)) == rhs i)).card := by
  intro b; obtain ⟨t,ht⟩ := odd
  have bound := (constant_assignment_e3lin scope rhs).2
  dsimp only [b] at bound ⊢; omega
