/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SubspaceIteration
import MathlibExt.Analysis.SubspaceIteration.SpectralDecay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of subspace iteration

The starting column for a negative dominant eigenvalue is not itself an eigenvector. Its
subdominant component disappears under iteration, but its leading component changes sign.
A nilpotent Jordan block separately tests generalized, rather than ordinary, eigenspaces.
-/

open Filter Matrix InnerProductSpace MathlibExt.LinearAlgebra.SpectralProjectors
open WantedExt.Analysis.SubspaceIterationWanted
open scoped Matrix Topology

namespace MathlibExtTest.Analysis.SubspaceIteration

private def μ : Fin 2 → ℂ := ![-2, 1]
private def A := Matrix.diagonal μ
private def e (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
private def X : Matrix (Fin 2) (Fin 1) ℂ := fun r _ ↦ (e 0 + e 1) r

private theorem eig (i : Fin 2) :
    e i ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) (μ i) := by
  apply Module.End.eigenspace_le_maxGenEigenspace
  apply Module.End.mem_eigenspace_iff.mpr
  ext r
  by_cases hr : r = i <;> simp [A, e, Matrix.mulVec_diagonal, hr]

private theorem proj_start : spectralProjector A (μ 0) *ᵥ (e 0 + e 1) = e 0 := by
  classical
  rw [← Matrix.toLinAlgEquiv'_apply, spectralProjector, AlgEquiv.apply_symm_apply, map_add]
  have hn : μ 1 ≠ μ 0 := by norm_num [μ]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (e 0))
  · exact projector_eq_self_of_mem _ id _ (i := μ 0) (eig 0)
  · exact projector_eq_zero_of_mem _ id _ (i := μ 0) (j := μ 1) hn (eig 1)

example : ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ = 1) ∧
    Tendsto (fun k ↦ c k • gramSchmidtNormed ℂ
      (fun j ↦ WithLp.toLp 2 ((A ^ k * X).col j)) (0 : Fin 1)) atTop (𝓝 (WithLp.toLp 2 (e 0))) := by
  classical
  have hsp : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots := by
    rw [A, Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [List.ofFn_succ, μ]
    rfl
  have hord : Antitone (fun i ↦ ‖μ i‖) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [μ] at *
  have hgap (j : Fin 2) (hj : j.val < 1) : ‖μ ⟨j.val + 1, by omega⟩‖ < ‖μ j‖ := by
    have he : j = 0 := Fin.ext (by omega)
    subst j
    norm_num [μ]
  have htri : A.IsUpperTriangular := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ h.ne'
  have hdiag (j : Fin 1) : A (Fin.castLE (by decide : 1 ≤ 2) j)
      (Fin.castLE (by decide : 1 ≤ 2) j) = μ (Fin.castLE (by decide : 1 ≤ 2) j) := by simp [A]
  have h := subspace_iteration_convergence (by decide : 1 < 2) A μ hsp hord hgap 1 A
    (Submonoid.one_mem _) htri (by simp) hdiag X
  dsimp only at h
  have hr : ∀ (p : ℕ) (hp : p ≤ 1),
      ((∑ t ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < p), spectralProjector A (μ t)) *
        X.submatrix id (Fin.castLE hp)).rank = p := by
    intro p hp
    interval_cases p
    · exact Nat.le_zero.mp (Matrix.rank_le_width _)
    · have hs : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
      rw [hs, Finset.sum_singleton, Matrix.rank_eq_finrank_span_cols]
      have hc : Set.range ((spectralProjector A (μ 0) * X.submatrix id (Fin.castLE hp)).col) =
          {e 0} := by
        ext w
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          exact proj_start
        · rintro rfl
          exact ⟨0, proj_start⟩
      rw [hc, finrank_span_singleton]
      intro hz
      have hh := congrFun hz 0
      simp [e] at hh
  have he : (fun r : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) r
      (Fin.castLE (by decide : 1 ≤ 2) (0 : Fin 1))) = e 0 := by
    ext r
    fin_cases r <;> simp [e, Matrix.one_apply]
  rw [← he]
  exact h hr 0

example : Tendsto (fun k : ℕ ↦ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ k *ᵥ e 1)
    atTop (𝓝 0) := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let f : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLinAlgEquiv' N
  have hN : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : e 1 ∈ f.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    simp [f, ← map_pow, hN]
  have hl := f.tendsto_scaled_pow_of_mem_maxGenEigenspace (τ := 1) (by norm_num) hmem
  simpa only [inv_one, one_pow, one_smul, f, ← map_pow, Matrix.toLinAlgEquiv'_apply] using hl

-- Checking only the full projected block would miss a failed leading prefix.
private def d : Fin 3 → ℂ := ![3, 2, 1]
private def B := Matrix.diagonal d
private def cols : Fin 2 → Fin 3 := ![1, 0]
private def Y : Matrix (Fin 3) (Fin 2) ℂ := fun r j ↦ (Pi.single (cols j) 1 : Fin 3 → ℂ) r

private theorem comp_col (a b : Fin 3) :
    spectralProjector B (d a) *ᵥ Pi.single b (1 : ℂ) =
      if d a = d b then Pi.single b 1 else 0 := by
  classical
  have hb : Pi.single b (1 : ℂ) ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' B) (d b) := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    apply Module.End.mem_eigenspace_iff.mpr
    ext r
    by_cases hr : r = b <;> simp [B, Matrix.mulVec_diagonal, hr]
  rw [← Matrix.toLinAlgEquiv'_apply, spectralProjector, AlgEquiv.apply_symm_apply]
  split_ifs with h
  · rw [h]
    exact projector_eq_self_of_mem _ id _ (i := d b) hb
  · exact projector_eq_zero_of_mem _ id _ (i := d a) (j := d b) (fun he ↦ h he.symm) hb

example : ((spectralProjector B (d 0) + spectralProjector B (d 1)) * Y).rank = 2 ∧
    spectralProjector B (d 0) *ᵥ Y.col 0 = 0 := by
  classical
  have hcols : Function.Injective cols := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [cols]
  have hfixed : (spectralProjector B (d 0) + spectralProjector B (d 1)) * Y = Y := by
    apply Matrix.ext_col
    intro j
    rw [Matrix.col_mul_eq_mulVec_col, Matrix.add_mulVec]
    change _ *ᵥ Pi.single (cols j) 1 + _ *ᵥ Pi.single (cols j) 1 = Pi.single (cols j) 1
    rw [comp_col, comp_col]
    fin_cases j <;> norm_num [cols, d]
  constructor
  · rw [hfixed, Matrix.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card ((Pi.linearIndependent_single_one (Fin 3) ℂ).comp cols hcols)
  · change spectralProjector B (d 0) *ᵥ Pi.single (1 : Fin 3) 1 = 0
    exact (comp_col 0 1).trans (ite_eq_right (by norm_num [d]))

end MathlibExtTest.Analysis.SubspaceIteration
