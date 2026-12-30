/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NumericalTaxonomyNPComplete

namespace MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy

open MetaMathlibExt.BitstringEncoding

/-- Both conclusions concern the same bitstring language. -/
example : numericalTaxonomyDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L numericalTaxonomyDec :=
  numericalTaxonomy_npComplete

/-- No off-diagonal distances are required for an empty matrix. -/
example : numericalTaxonomyDec (bitEncode (([], (0, 1)) : NumericalTaxonomyInstance)) = true := by
  simp only [numericalTaxonomyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ _ => 0, ?_, ?_, ?_⟩
  · exact MathlibExt.Biology.Phylogenetics.Buneman.isTreeMetric_of_fourPointCondition _
      (fun _ => rfl) (fun _ _ => rfl) (fun a => Fin.elim0 a)
  · exact fun a => Fin.elim0 a
  · exact fun a => Fin.elim0 a

/-- Zero error cannot fit distinct points whose prescribed distance is zero. -/
example : numericalTaxonomyDec (bitEncode
    (([[(0, 1), (0, 2)], [(0, 3), (0, 1)]], (0, 1)) : NumericalTaxonomyInstance)) = false := by
  simp only [numericalTaxonomyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, d, _, hpos, hfit⟩
  have h : d 0 1 ≤ 0 := by
    have hh := hfit 0 1 (by decide)
    simpa [entry, cell, ratValue] using (le_abs_self _).trans hh
  exact (hpos 0 1 (by decide)).not_ge h

end MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy
