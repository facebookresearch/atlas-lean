/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EnumeratingNumberFieldsTheorem1

/-!
# A simultaneous bound on the size of a nonsingular model
-/

namespace MathlibExtTest.NumberTheory.EnumeratingNumberFieldsTheorem1

open MathlibExt.NumberTheory.EnumeratingNumberFieldsWanted.EnumeratingNumberFields
open AlgebraicGeometry Real

example : ∃ C : ℕ, ∀ n ≥ C, ∀ K : NumberFieldOfDegree n,
    ∃ r : ℕ, ∃ E : Fin r → MvPolynomial (Fin r) ℤ,
      (∀ i, (r : ℝ) + (E i).totalDegree ≤ 2 * C * log n) ∧
      let X := nonsingularOpen fun i ↦ (E i).map (algebraMap ℤ ℚ)
      ∃ Z, ∃ hZ : Z ∈ irreducibleComponents X,
        Nonempty (X.irreducibleComponent Z hZ ≅ Spec (.of K)) := by
  obtain ⟨C, _, h⟩ := theorem_1
  refine ⟨C, fun n hn K ↦ ?_⟩
  obtain ⟨r, d, hr, hd, _, E, he, _, hX⟩ := h n hn K
  refine ⟨r, E, fun i ↦ ?_, hX⟩
  have hi : ((E i).totalDegree : ℝ) ≤ d := by exact_mod_cast he i
  linarith

end MathlibExtTest.NumberTheory.EnumeratingNumberFieldsTheorem1
