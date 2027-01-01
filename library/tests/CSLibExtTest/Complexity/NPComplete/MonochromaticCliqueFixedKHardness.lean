/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKHardness

/-! # Tests for the fixed-clique reduction -/

namespace CSLibExtTest.Complexity.NPComplete.MonochromaticCliqueFixedKHardness

open MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK

/-- The reduction includes the smallest permitted order. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (monochromaticCliqueFixedKDec 4) :=
  satDec_polyManyOneRed_monochromaticCliqueFixedK 4 le_rfl

open Cslib.CookLevin

/-- The same reduction rejects the empty bit string but accepts the encoded empty formula. -/
example (k : ℕ) (hk : 4 ≤ k) :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      monochromaticCliqueFixedKDec k (f []) = false ∧
      monochromaticCliqueFixedKDec k (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_monochromaticCliqueFixedK k hk
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
  have good : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  exact ⟨f, hf, by rw [← h, satDec, ite_eq_right bad], by rw [← h, satDec, ite_eq_left good]⟩

end CSLibExtTest.Complexity.NPComplete.MonochromaticCliqueFixedKHardness
