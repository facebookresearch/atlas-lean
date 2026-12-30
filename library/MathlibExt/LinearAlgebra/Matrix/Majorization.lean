/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
For the adapted theorem statement only:

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): the statements below are
restated from Axiomatic-AI/AxQM at commit 2ccf167efca86eb5164f1df8cedb72b84626b479 (branch
`independent`), "AxQM, a proof-synthesis benchmark for quantum computing and quantum information,
Copyright (c) 2026 Axiomatic AI", whose source files carry the header "Copyright (c) 2026
Axiomatic_AI. All rights reserved. Released under Apache 2.0 license as described in the file
LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`,
`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`. AxQM's NOTICE file states that each
task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by item
number, that the book is not reproduced and no passage of it is quoted, and that rights in the book
remain with its rights holders; the attribution notices of that NOTICE file that pertain to this
file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: statements restated on Mathlib
definitions (`Matrix.IsHermitian.eigenvalues`, `Matrix.unitaryGroup`, `Equiv.Perm.permMatrix`) with
AxQM's `Majorize` written out. Only the statement of `majorize_iff_exists_sum_smul_unitary_conj`
is adapted here; the proof is new.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Convex.Birkhoff
import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations

/-!
# Majorization and mixtures of unitary conjugates

In eigenbases, permutation matrices implement the permutations in vector majorization.
Conversely, taking the diagonal of a unitary conjugate of a diagonal matrix acts on its
entries by a doubly stochastic matrix. Birkhoff's theorem turns the average of these matrices
back into a mixture of permutations.
-/

open Matrix Unitary

namespace MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

universe u w

variable {n : Type u} [Fintype n] [DecidableEq n]

section

variable {𝕜 : Type w} [RCLike 𝕜]

private theorem diagonal_sum_perm (y : n → ℝ) (w : Equiv.Perm n → ℝ) :
    diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ (∑ σ, w σ • (σ.permMatrix ℝ *ᵥ y))) =
      ∑ σ, w σ • (σ.permMatrix 𝕜 * diagonal (RCLike.ofReal ∘ y) * (σ.permMatrix 𝕜)ᴴ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, conjTranspose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply,
    Equiv.Perm.inv_def, Equiv.symm_symm, id_eq, diagonal_apply, Equiv.apply_eq_iff_eq,
    Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec]
  by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]

-- Take diagonal entries of both unitary identities and of the conjugation itself.
private theorem exists_doublyStochastic_diagonal_conj (V : unitaryGroup n 𝕜) (y : n → ℝ) :
    ∃ D ∈ doublyStochastic ℝ n, ∀ i,
      conjStarAlgAut ℝ _ V (diagonal (RCLike.ofReal ∘ y)) i i = ((D *ᵥ y) i : 𝕜) := by
  refine ⟨Matrix.of fun i j ↦ ‖V i j‖ ^ 2, mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j ↦ sq_nonneg _, ?_, ?_⟩, ?_⟩
  · intro i
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [Matrix.of_apply, RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_one,
      Matrix.mul_apply, coe_star, Matrix.star_apply, RCLike.star_def, RCLike.mul_conj,
      one_apply_eq] using congrArg (fun A : Matrix n n 𝕜 ↦ A i i) (coe_mul_star_self V)
  · intro j
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [Matrix.of_apply, RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_one,
      Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, RCLike.conj_mul,
      one_apply_eq] using congrArg (fun A : Matrix n n 𝕜 ↦ A j j) (coe_star_mul_self V)
  · intro i
    rw [conjStarAlgAut_apply, Matrix.mul_apply, mulVec, dotProduct, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_diagonal, Function.comp_apply, Matrix.star_apply, RCLike.star_def,
      mul_right_comm, RCLike.mul_conj, Matrix.of_apply, RCLike.ofReal_mul, RCLike.ofReal_pow]

private theorem exists_doublyStochastic_of_diagonal_mix {k : ℕ} {p : Fin k → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (V : Fin k → unitaryGroup n 𝕜)
    {x y : n → ℝ} (h : diagonal (RCLike.ofReal ∘ x) =
      ∑ j, p j • conjStarAlgAut ℝ _ (V j) (diagonal (RCLike.ofReal ∘ y))) :
    ∃ D ∈ doublyStochastic ℝ n, x = D *ᵥ y := by
  choose D hD hdiag using fun j ↦ exists_doublyStochastic_diagonal_conj (V j) y
  refine ⟨∑ j, p j • D j, convex_doublyStochastic.sum_mem (fun j _ ↦ hp j) hs
    (fun j _ ↦ hD j), ?_⟩
  funext i
  apply RCLike.ofReal_injective (K := 𝕜)
  simpa only [diagonal_apply_eq, Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply,
    hdiag, RCLike.real_smul_eq_coe_mul, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sum, RCLike.ofReal_mul] using
    congrArg (fun A : Matrix n n 𝕜 ↦ A i i) h

end

/-- **Uhlmann's majorization theorem** (Nielsen and Chuang, Theorem 12.13). For Hermitian matrices
`H` and `K`, the eigenvalues of `H` are majorized by those of `K` iff `H` is a convex combination of
unitary conjugates of `K`, `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†`.

Lean variant: majorization is written out as equal eigenvalue sums together with: every sum of `k`
eigenvalues of `H` is at most some sum of `k` eigenvalues of `K`. This is AxQM's `Majorize`, which
bounds each such sum by the largest sum of `k` eigenvalues of `K`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 12.13; restated
from Axiomatic AI's AxQM `Matrix.IsHermitian.majorize_iff_exists_sum_smul_unitary_conj`
(`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`, Axiomatic-AI/AxQM@2ccf167,
Apache-2.0). -/
public theorem majorize_iff_exists_sum_smul_unitary_conj {𝕜 : Type w} [RCLike 𝕜]
    {H K : Matrix n n 𝕜} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((∑ i, hH.eigenvalues i = ∑ i, hK.eigenvalues i) ∧
      ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧
        ∑ i ∈ s, hH.eigenvalues i ≤ ∑ i ∈ t, hK.eigenvalues i) ↔
      ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix n n 𝕜),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup n 𝕜) ∧
          H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  classical
  rw [majorize_iff_exists_sum_perm]
  have hKdiag : conjStarAlgAut ℝ _ (star hK.eigenvectorUnitary) K =
      diagonal (RCLike.ofReal ∘ hK.eigenvalues) := hK.conjStarAlgAut_star_eigenvectorUnitary
  constructor
  · rintro ⟨w, hw, hs, hx⟩
    let P (σ : Equiv.Perm n) : unitaryGroup n 𝕜 := ⟨σ.permMatrix 𝕜, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
        ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩
    let V (σ : Equiv.Perm n) := hH.eigenvectorUnitary * P σ * star hK.eigenvectorUnitary
    let e := (Fintype.equivFin (Equiv.Perm n)).symm
    refine ⟨_, w ∘ e, fun j ↦ (V (e j)).val, fun j ↦ hw _, (e.sum_comp w).trans hs,
      fun j ↦ (V (e j)).property, ?_⟩
    refine Eq.trans ?_ (e.sum_comp (fun σ ↦ w σ • conjStarAlgAut ℝ _ (V σ) K)).symm
    calc
      H = conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) :=
        hH.spectral_theorem
      _ = _ := by
        rw [hx, diagonal_sum_perm, map_sum]
        simp only [map_smul, V, conjStarAlgAut_mul_apply, hKdiag]
        rfl
  · rintro ⟨k, p, U, hp, hs, hU, h⟩
    let V (j : Fin k) : unitaryGroup n 𝕜 :=
      star hH.eigenvectorUnitary * ⟨U j, hU j⟩ * hK.eigenvectorUnitary
    have hmix : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        ∑ j, p j • conjStarAlgAut ℝ _ (V j) (diagonal (RCLike.ofReal ∘ hK.eigenvalues)) := by
      calc
        _ = conjStarAlgAut ℝ _ (star hH.eigenvectorUnitary) H :=
          hH.conjStarAlgAut_star_eigenvectorUnitary.symm
        _ = _ := by
          have hspec : conjStarAlgAut ℝ _ hK.eigenvectorUnitary
              (diagonal (RCLike.ofReal ∘ hK.eigenvalues)) = K := hK.spectral_theorem.symm
          refine (congrArg (conjStarAlgAut ℝ _ (star hH.eigenvectorUnitary)) h).trans ?_
          simp only [map_sum, map_smul, V, conjStarAlgAut_mul_apply, hspec]
          rfl
    obtain ⟨D, hD, hx⟩ := exists_doublyStochastic_of_diagonal_mix hp hs V hmix
    obtain ⟨w, hw, hw₁, hwD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
    refine ⟨w, hw, hw₁, ?_⟩
    rw [hx, ← hwD, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]

end MathlibExt.LinearAlgebra.Matrix.MajorizationWanted
