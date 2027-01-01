/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SeparableFidelity

noncomputable section
open Matrix Ensemble PhyslibExt.QuantumInfo.SeparableFidelity
open scoped Matrix ComplexOrder MatrixOrder
namespace PhyslibExtTest.QuantumInfo.SeparableFidelity

/-- A nonreal pure state with unequal Schmidt coefficients; the qutrit has an unused level. -/
private def ψ : Ket (Fin 2 × Fin 3) where
  vec p := (!![3 / 5, 0, 0; 0, 4 * Complex.I / 5, 0] : Matrix (Fin 2) (Fin 3) ℂ) p.1 p.2
  normalized' := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, norm_div, norm_mul]
/-- A product state carried by the otherwise unused qutrit flag. -/
private abbrev flag : Ket (Fin 2 × Fin 3) := Ket.basis (1, 2)
private lemma top {v : Ket (Fin 2 × Fin 3)} (a b : ℝ) (ab : a ≤ b)
    (hm : (MState.pure v).traceRight.m = diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ))) :
    largestSchmidtSq v = b := by
  let H := (MState.pure v).traceRight.Hermitian; let t := largestSchmidtSq v
  have ub : (MState.pure v).traceRight.m ≤ b • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply sub_nonneg.mp; apply Matrix.nonneg_iff_posSemidef.mpr
    have eq : b • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (MState.pure v).traceRight.m =
        diagonal (fun i ↦ ((![b - a, 0] i : ℝ) : ℂ)) := by
      rw [hm]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
    rw [eq]; apply PosSemidef.diagonal; intro i; change (0 : ℂ) ≤ ((![b - a, 0] i : ℝ) : ℂ)
    fin_cases i <;> simp [ab]
  have le : t ≤ b := Finset.sup'_le _ _
    (fun i _ ↦ (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H b).mpr ub i)
  have lb := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H t).mp
    (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i))
  have dg : (0 : ℂ) ≤ (t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (MState.pure v).traceRight.m) 1 1 :=
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr lb)).diag_nonneg
  rw [hm] at dg; have h := (Complex.nonneg_iff.mp dg).1
  simp [Complex.real_smul] at h; exact le_antisymm le h
private lemma ψ_value : largestSchmidtSq ψ = 16 / 25 := by
  apply top (9 / 25) _ (by norm_num); ext i j
  change ∑ k : Fin 3, (MState.pure ψ).m (i, k) (j, k) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [MState.pure_apply, ψ, Ket.apply, Fin.sum_univ_three,
      diagonal_apply, map_ofNat, Complex.I_sq]
  ring_nf; norm_num [Complex.I_sq]
private lemma flag_value : largestSchmidtSq flag = 1 := by
  apply top 0 _ (by norm_num); ext i j; change ∑ k : Fin 3, (MState.pure flag).m (i, k) (j, k) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [MState.pure_apply, flag, Ket.basis, Ket.apply, Fin.sum_univ_three, diagonal_apply]

-- For a pure probe the entire optimization over mixed separable states gives 16/25, not 4/5.
example : IsGreatest {s | ∃ σ : MState (Fin 2 × Fin 3), σ.IsSeparable ∧
    s = ((MState.pure ψ).fidelity σ) ^ 2} (16 / 25) := by
  obtain ⟨t, sep, ens⟩ := exists_common_maximum (MState.pure ψ)
  obtain ⟨n, E, hE, ht⟩ := ens.1
  have term (i) : (E.distr i : ℝ) * largestSchmidtSq (E.states i) =
      (E.distr i : ℝ) * (16 / 25) := by
    by_cases z : E.distr i = 0
    · simp [z]
    · have e := mix_pEnsemble_pure_iff_pure.mp hE i z
      have h : largestSchmidtSq (E.states i) = largestSchmidtSq ψ :=
        congrArg (fun σ : MState (Fin 2 × Fin 3) ↦
          Finset.univ.sup' Finset.univ_nonempty σ.traceRight.Hermitian.eigenvalues) e
      rw [h, ψ_value]
  simp_rw [term] at ht; rw [← Finset.sum_mul, E.distr.normalized, one_mul] at ht; rwa [ht] at sep

/-- The mixed probe uses both an entangled branch and an orthogonal product flag. -/
private def E : PEnsemble (Fin 2 × Fin 3) (Fin 2) := ⟨![flag, ψ], ProbDistribution.uniform⟩
-- For this particular ensemble, reweighting the best product vectors gives squared fidelity
-- at least 41/50 (their optimal weights for this ensemble are 25/41 and 16/41).
example : ∃ σ : MState (Fin 2 × Fin 3), σ.IsSeparable ∧
    41 / 50 ≤ ((mix (toMEnsemble E)).fidelity σ) ^ 2 := by
  obtain ⟨t, sep, ens⟩ := exists_common_maximum (mix (toMEnsemble E))
  obtain ⟨σ, hs, eq⟩ := sep.1; refine ⟨σ, hs, ?_⟩; rw [← eq]
  apply ens.2; refine ⟨2, E, rfl, ?_⟩; rw [Fin.sum_univ_two]
  change (41 / 50 : ℝ) = (ProbDistribution.uniform (0 : Fin 2) : ℝ) * largestSchmidtSq flag+
    (ProbDistribution.uniform (1 : Fin 2) : ℝ) * largestSchmidtSq ψ
  rw [ψ_value, flag_value]; norm_num [ProbDistribution.uniform_def]

end PhyslibExtTest.QuantumInfo.SeparableFidelity
