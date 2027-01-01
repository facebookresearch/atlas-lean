/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.VecPermutation
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Domains.Biology.Ecology.Leslie
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Vec-permutation matrix and age-by-stage projection matrices

This file defines the age-by-stage projection matrix `ageStageProjection` and proves its
block-Leslie form `ageStageProjection_blockLeslie` (`vecPerm` and `vecPerm_spec` are in
`MathlibExt.LinearAlgebra.Matrix.VecPermutation`, and `ageStage_marginals` is in
`MathlibExt.LinearAlgebra.Matrix.AgeStageMarginals`).

## References

* H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
  "Age × stage-classified demographic analysis: a comprehensive approach",
  Ecological Monographs 88(4) (2018), 560–584, https://doi.org/10.1002/ecm.1306.
-/

@[expose] public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- The **age-by-stage projection matrix** `Ã = Kᵀ 𝔻 K 𝕌 + Kᵀ ℍ K 𝔽`, where `K` is the
vec-permutation matrix and `𝕌 = ∑_j E_jj ⊗ U_j`, `𝔽 = ∑_j E_jj ⊗ F_j`, `𝔻 = ∑_i E_ii ⊗ D_i`
and `ℍ = ∑_i E_ii ⊗ H_i` are the block-diagonal matrices of the age-specific stage transitions
`U_j`, the age-specific fertilities `F_j`, the stage-specific age advancement `D_i` and the
stage-specific offspring age assignment `H_i`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (1)–(4), (10)–(13) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
noncomputable def ageStageProjection (s ω : ℕ)
    (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ) :
    Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
  let K := vecPerm s ω
  let Ubar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ U j
  let Fbar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ F j
  let Dbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ D i
  let Hbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H i
  Kᵀ * Dbar * K * Ubar + Kᵀ * Hbar * K * Fbar

private lemma vecPerm_apply (s ω : ℕ) (p : Fin s × Fin ω) (q : Fin ω × Fin s) :
    vecPerm s ω p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  simp only [vecPerm, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  trans ∑ i' : Fin s, ∑ j' : Fin ω, if i' = i ∧ j' = a ∧ i' = b ∧ j' = j then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    by_cases h1 : i' = i ∧ j' = a <;> by_cases h2 : i' = b ∧ j' = j <;> simp [h1, h2]
  · by_cases h : i = b ∧ j = a
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
      have hne : ¬(i' = i ∧ j' = a ∧ i' = b ∧ j' = j) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact h ⟨rfl, rfl⟩
      simp [hne]

private lemma blockDiag_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix κ κ ℝ) (p q : ι × κ) :
    (∑ i, (single i i (1 : ℝ)) ⊗ₖ M i) p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp only [hij, ite_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ¬(k = i ∧ k = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp [hne]

private lemma vecPerm_conj_blockDiag_mul (s ω : ℕ)
    (M : Fin s → Matrix (Fin ω) (Fin ω) ℝ) (N : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin ω) (i k : Fin s) :
    ((vecPerm s ω)ᵀ * (∑ r, (single r r (1 : ℝ)) ⊗ₖ M r) * vecPerm s ω *
      (∑ j, (single j j (1 : ℝ)) ⊗ₖ N j)) (a, i) (b, k) = M i a b * N b i k := by
  have hconj : ∀ (x y : Fin ω × Fin s),
      ((vecPerm s ω)ᵀ * (∑ r, (single r r (1 : ℝ)) ⊗ₖ M r) * vecPerm s ω) x y =
        if x.2 = y.2 then M x.2 x.1 y.1 else 0 := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecPerm_apply, blockDiag_apply]
    rw [Finset.sum_eq_single (y2, y1)]
    · simp only [and_self, ite_true, mul_one]
      rw [Finset.sum_eq_single (x2, x1)]
      · simp
      · intro ⟨r1, r2⟩ _ hr
        have hne : ¬(r1 = x2 ∧ r2 = x1) := fun ⟨h1, h2⟩ => hr (Prod.ext h1 h2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨q1, q2⟩ _ hq
      have hne : ¬(q1 = y2 ∧ q2 = y1) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mul_apply, hconj, blockDiag_apply]
  rw [Finset.sum_eq_single (b, i)]
  · simp
  · intro ⟨b', k'⟩ _ hbk
    by_cases h1 : i = k' <;> by_cases h2 : b' = b
    · exact absurd (Prod.ext h2 h1.symm) hbk
    · simp [h2]
    · simp [h1]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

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
public theorem ageStageProjection_blockLeslie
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
  have _ : (∀ j i k, 0 ≤ U j i k) ∧ (∀ j i k, 0 ≤ F j i k) := ⟨hU, hF⟩
  intro a b i k
  simp only [ageStageProjection, Matrix.add_apply, vecPerm_conj_blockDiag_mul, hD i, hH i,
    MathlibExt.Biology.Ecology.Leslie.leslieMatrix, Matrix.of_apply]
  split_ifs <;> ring

end WantedExt.Biology.VecPermutationWanted
