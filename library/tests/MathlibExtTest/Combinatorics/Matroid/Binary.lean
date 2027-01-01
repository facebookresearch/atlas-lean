/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.BinaryFundamentalBasis

open Matroid Finset MathlibExt.InformationTheory.MinimalSupportDecodingMoves

namespace BinaryMatroidTests

variable {α : Type*} {M : Matroid α} [M.Finite]
  (R : DivisionRingRepresentation (ZMod 2) M)

-- A zero column is a one-element circuit, even when the ground set is a proper subset.
example (i : M.E) : M.IsCircuit {i.val} ↔ R.vec i = 0 := by
  have h := R.isCircuit_iff_atom_zeroSum {i}
  simpa [Atom, ssubset_singleton_iff] using h

-- The empty list witnesses membership of the zero word.
example :
    letI := M.ground_finite.fintype
    (0 : M.E → (ZMod 2)ᵐᵒᵖ) ∈ LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec) := by
  apply (R.binary_cycleSpace_eq_ker.1 0).mpr
  exact ⟨[], by simp, by simp, by simp⟩

-- When the whole ground is a base there are no off-base coordinates.
example (h : M.IsBase M.E) :
    letI := M.ground_finite.fintype
    Module.finrank (ZMod 2)ᵐᵒᵖ (LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec)) = 0 := by
  obtain ⟨_, _, _, hdim⟩ := R.binary_fundamentalCircuit_basis h
  simpa using hdim

-- Each fundamental basis vector has coefficient one at its indexing element.
example {B : Set α} (h : M.IsBase B) (j : ↥(M.E \ B)) :
    letI := M.ground_finite.fintype
    ∃ x ∈ LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec),
      x ⟨j.val, j.property.1⟩ = 1 := by
  let _ := (M.ground_finite.sdiff (t := B)).fintype
  obtain ⟨φ, _, hb, _⟩ := R.binary_fundamentalCircuit_basis h
  refine ⟨_, ((Module.Basis.ofEquivFun φ) j).property, ?_⟩
  rw [hb, ite_eq_left (M.mem_fundCircuit _ _)]

end BinaryMatroidTests
