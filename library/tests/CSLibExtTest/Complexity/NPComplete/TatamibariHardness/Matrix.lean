/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Matrix

open MetaMathlibExt.Complexity.NPComplete Tatamibari Block
open DominatingSetPartialGrid.Construction

-- An absent variable stays absent, including padding at the end of the clause.
example :
    let bits := paddedBits 3 [[none, some false], [some true]]
    let p := polarity 3 (fun k => bits.getD k false)
    p 0 0 = none ∧ p 0 1 = some false ∧ p 1 0 = some true ∧ p 1 2 = none := by
  decide

-- The two signs of a single variable cannot simultaneously hold.
example :
    let φ := [[some true], [some false]]
    let p := polarity 1 (fun k => (paddedBits 1 φ).getD k false)
    ¬TatamibariFeasible (board 1 p φ.length).enclosed := by
  intro φ p h
  obtain ⟨v, hv⟩ := (matrix_iff (φ := [[some true], [some false]]) (n := 1)
    (bit := fun k => (paddedBits 1 [[some true], [some false]]).getD k false)
    (by simp) (fun _ hk => List.getD_eq_getElem _ _ hk)).2.mp h
  obtain ⟨i, a, hi, ha⟩ := hv [some true] (by simp)
  obtain ⟨j, b, hj, hb⟩ := hv [some false] (by simp)
  cases i <;> cases j <;> simp_all
