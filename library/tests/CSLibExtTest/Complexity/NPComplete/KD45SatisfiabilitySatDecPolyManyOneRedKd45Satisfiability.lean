/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KD45SatisfiabilitySatDecPolyManyOneRedKd45Satisfiability
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open Cslib.CookLevin

/-- The reduction is a polynomial-time map that preserves the decision on every bit string. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, satDec x = kd45SatisfiabilityDec (f x) :=
  satDec_polyManyOneRed_kd45Satisfiability

/-- Composed with the Cook–Levin theorem, KD45 SATISFIABILITY is NP-hard. -/
example : Cslib.Complexity.NPHard kd45SatisfiabilityDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_kd45Satisfiability

/-- The satisfiable formula `x₀ ∧ (¬x₀ ∨ x₁)` is sent to an accepted KD45 instance. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    kd45SatisfiabilityDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_kd45Satisfiability
  refine ⟨f, hf, ?_⟩
  rw [← he, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
  refine ⟨fun _ => true, ?_⟩
  simp

/-- The unsatisfiable formula `x₀ ∧ ¬x₀` is sent to a rejected KD45 instance. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    kd45SatisfiabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_kd45Satisfiability
  refine ⟨f, hf, ?_⟩
  rw [← he, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, h₁, h₁'⟩ := hv _ (List.mem_cons_self ..)
  obtain ⟨_, _, h₂, h₂'⟩ := hv _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  simp_all

/-- A bit string that encodes no CNF formula is rejected by SAT, so its image is rejected. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    kd45SatisfiabilityDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_kd45Satisfiability
  refine ⟨f, hf, ?_⟩
  rw [← he]
  simp [satDec, SATLang, IsSATEncoded, encodeCNF]

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
