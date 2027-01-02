/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange

/-!
# Sanity checks for the SAT to cubic HAMILTONIAN PATH reduction

Tests covered in this file:
- Public statement check for `satDec_polyManyOneRed_hamiltonianPathCubic`.
- Boundary checks on the reduction: an empty conjunction maps to an accepted instance, a
  contradictory pair of unit clauses maps to a rejected instance, and invalid encodings are
  rejected.
- Public statement check for `polyLength`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicHardness

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec hamiltonianPathCubicDec :=
  satDec_polyManyOneRed_hamiltonianPathCubic

-- Boundary checks on the reduction: an empty conjunction and a contradictory pair of unit
-- clauses map to accepted and rejected cubic instances respectively, and invalid encodings
-- are rejected.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianPathCubicDec (f (encodeCNF [])) = true ∧
    hamiltonianPathCubicDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → hamiltonianPathCubicDec (f x) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_hamiltonianPathCubic
  refine ⟨f, hf, ?_, ?_, fun x hx => (hred x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← hred, satDec_encodeCNF]
    exact ⟨fun _ => true, fun _ h => by simp at h⟩
  · rw [← hred, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨val, hsat⟩
    obtain ⟨v1, p1, hm1, hv1⟩ := hsat [(0, true)] (by simp)
    obtain ⟨v2, p2, hm2, hv2⟩ := hsat [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩
    rcases hm2 with ⟨rfl, rfl⟩
    simp_all

-- Confirm `polyLength` remains available with its public type.
example : Cslib.Complexity.IsPolyTime
    (fun x : List Bool => MetaMathlibExt.BitstringEncoding.bitEncode x.length) :=
  Cslib.Complexity.PolynomialEncoding.FrameLoop.polyLength

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicHardness
