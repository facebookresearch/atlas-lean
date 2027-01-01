/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AgeStageProjection
public import Domains.Biology.Ecology.Leslie

/-! # Block-Leslie form of the age-by-stage projection matrix -/

public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix MathlibExt.Biology.Ecology.Leslie

-- `hU` and `hF` express nonnegativity of demographic rates in the model. The entry formula
-- `ageStageProjection_apply` and its specialization here hold for arbitrary real entries.
set_option linter.unusedVariables false in
/-- **Block-Leslie form of the age-by-stage projection matrix.** Let `U_j, F_j ≥ 0`. If every
`D_i` has ones on the subdiagonal and in the `(ω, ω)` corner and zeros elsewhere, and every `H_i`
has ones in its first row and zeros elsewhere, then the age-by-stage projection matrix is the
block-Leslie matrix: its `(a, b)` block is `F_b` in the first block row, `U_b` on the block
subdiagonal and `U_ω` in the `(ω, ω)` block, and `0` elsewhere; with one age class, fertility and
terminal survival add.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (6), (7) and (14),
https://doi.org/10.1002/ecm.1306. -/
theorem ageStageProjection_blockLeslie
    (s ω : ℕ) (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ)
    (hU : ∀ j i k, 0 ≤ U j i k) (hF : ∀ j i k, 0 ≤ F j i k)
    (hD : ∀ i, D i =
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin ω => 0) (fun _ => 1) +
        (of fun (a b : Fin ω) => if a.val + 1 = ω ∧ b = a then (1 : ℝ) else 0))
    (hH : ∀ i, H i =
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ => 1) (fun _ => 0)) :
    ∀ (a b : Fin ω) (i k : Fin s),
      ageStageProjection s ω U F D H (a, i) (b, k) =
        MathlibExt.Biology.Ecology.Leslie.leslieMatrix
          (fun j => F j i k) (fun j => U j i k) a b +
            (if a.val + 1 = ω ∧ b = a then U b i k else 0) := by
  intro a b i k
  rw [ageStageProjection_apply, hD, hH, Matrix.add_apply, of_apply, add_mul, add_right_comm]
  by_cases h : a.val = 0 <;> simp [leslieMatrix_apply, h, ite_mul]

end WantedExt.Biology.VecPermutationWanted
