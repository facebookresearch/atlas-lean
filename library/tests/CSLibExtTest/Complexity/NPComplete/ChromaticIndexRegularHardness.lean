/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularHardness

/-! Tests for `CSLibExt.Complexity.NPComplete.ChromaticIndexRegularHardness`. -/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

open Cslib.Complexity Cslib.CookLevin Cslib.Logic.LegacyPL

/-- The reduction preserves the answer on empty, malformed, satisfiable, and unsatisfiable
inputs. -/
example (k : ℕ) (hk : 3 ≤ k) :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      chromaticIndexRegularDec k (f []) = false ∧
      chromaticIndexRegularDec k (f [true]) = false ∧
      chromaticIndexRegularDec k (f (encodeCNF [])) = true ∧
      chromaticIndexRegularDec k (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hpoly, hred⟩ := satDec_polyManyOneRed_chromaticIndexRegular k hk
  have hnil : satDec [] = false := by
    have hn : ([] : List Bool) ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have := encodeCNF_length φ
      rw [hφ] at this
      simp at this
      omega
    simp [satDec, hn]
  have hbad : satDec [true] = false := by
    have hn : ([true] : List Bool) ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have hdec := decodeCNF_encodeCNF φ
      rw [hφ] at hdec
      have hnone : decodeCNF [true] = none := by decide
      simp [hnone] at hdec
    simp [satDec, hn]
  refine ⟨f, hpoly, (hred []).symm.trans hnil, (hred [true]).symm.trans hbad, ?_, ?_⟩
  · rw [← hred]
    have hmem : encodeCNF ([] : CNF) ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    simp [satDec, hmem]
  · rw [← hred]
    have hnmem : encodeCNF ([[(0, true)], [(0, false)]] : CNF) ∉ SATLang := by
      rintro ⟨φ, hφ, a, ha⟩
      have heq : φ = [[(0, true)], [(0, false)]] := by
        have h1 := decodeCNF_encodeCNF φ
        rw [hφ, decodeCNF_encodeCNF] at h1
        exact (Option.some.inj h1).symm
      subst heq
      cases h0 : a 0 <;> simp [h0] at ha
    simp [satDec, hnmem]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
