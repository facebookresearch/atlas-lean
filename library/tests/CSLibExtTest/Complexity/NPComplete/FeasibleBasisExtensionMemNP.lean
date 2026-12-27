/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeasibleBasisExtensionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension

open BitstringEncoding ComplexityTheory

example : feasibleBasisExtensionDec ∈ Cslib.Complexity.NP := feasibleBasisExtension_mem_NP

-- The only nonsingular choice is the first column, with determinant -1. The two
-- different encodings of -1 in the matrix and the right-hand side give solution 1.
private abbrev negativeBasis : FeasibleBasisExtensionInstance :=
  (1, 2, [[(1, 2), (0, 0)]], [(0, 1)], [])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode negativeBasis).length ∧ R (bitEncode negativeBasis, w)) ∧
    ∀ w, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hp, hR⟩ := feasibleBasisExtension_mem_NP
  refine ⟨p, R, hp, (hR _).mp ?_, fun w hw => ?_⟩
  · simp only [feasibleBasisExtensionDec, bitDecode_bitEncode, decide_eq_true_eq]
    let σ : Fin 1 → Fin 2 := fun _ => 0
    have hb : (matA negativeBasis).submatrix id σ = -1 := by
      ext j k
      fin_cases j
      fin_cases k
      norm_num [matA, intVal, σ, negativeBasis]
    refine ⟨by unfold WellFormed; decide, σ, fun _ _ _ => Subsingleton.elim _ _,
      by simp [negativeBasis], ?_, ?_⟩
    · rw [hb, Matrix.det_fin_one]
      simp
    · intro k
      rw [hb]
      fin_cases k
      simp [vecA, intVal, negativeBasis]
  · have h : bitDecode (α := FeasibleBasisExtensionInstance) [true] = none := rfl
    apply Bool.eq_false_iff.mpr
    intro ha
    have := (hR [true]).mpr ⟨w, hw, ha⟩
    simp [feasibleBasisExtensionDec, h] at this

end MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension
