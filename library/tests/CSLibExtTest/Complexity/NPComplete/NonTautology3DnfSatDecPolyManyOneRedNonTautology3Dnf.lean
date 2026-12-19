/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonTautology3DnfSatDecPolyManyOneRedNonTautology3Dnf
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to NON-TAUTOLOGY OF 3DNF

The reduction theorem supplies one polynomial-time map that sends a satisfiable CNF formula with
a four-literal clause to a 3DNF expression that is not a tautology, and sends both a contradictory
formula and a truncated encoding to rejected bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.NonTautology3DnfSatDecPolyManyOneRedNonTautology3Dnf

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      nonTautology3DnfDec
          (f (encodeCNF [[(0, true), (1, false), (2, true), (3, false)], [(1, true)]])) =
        true ∧
      nonTautology3DnfDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) =
        false ∧
      nonTautology3DnfDec (f [true]) = false := by
  obtain ⟨f, hf, hdec⟩ := satDec_polyManyOneRed_nonTautology3Dnf
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hdec]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← hdec, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp)
    obtain ⟨x, b, hmem, hval⟩ := hv [(0, true), (1, true)] (by simp)
    simp only [List.mem_cons] at hmem
    rcases hmem with hmem | hmem <;> cases hmem <;> simp_all
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- The reduction theorem, with its exact type.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec nonTautology3DnfDec :=
  satDec_polyManyOneRed_nonTautology3Dnf

end CSLibExtTest.Complexity.NPComplete.NonTautology3DnfSatDecPolyManyOneRedNonTautology3Dnf
