/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.SpectralMolecularGraphTheory.CoulsonRushbrookePairingTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coulson–Rushbrooke pairing theorem: tests

Concrete checks of the Coulson–Rushbrooke pairing theorem, uniform charge density, and converse on
$K_2$, the empty graph, the path $P_3$, an edgeless graph on three vertices, and $K_3$.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.CoulsonRushbrookePairingTheorem

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory Matrix

private abbrev K2 : SimpleGraph (Fin 2) := ⊤

private theorem K2_bipartite : K2.IsBipartiteWith ({0} : Set (Fin 2)) ({0} : Set (Fin 2))ᶜ := by
  refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [K2]

/-- Eigenvector, spectrum, and Hückel pairing on `K_2` with `S = {0}`. -/
private theorem K2_pairing :
    (K2.adjMatrix ℝ *ᵥ (Matrix.diagonal (partSign ({0} : Set (Fin 2))) *ᵥ ![1, 1]) =
      (-1 : ℝ) • (Matrix.diagonal (partSign ({0} : Set (Fin 2))) *ᵥ ![1, 1])) ∧
    (Finset.univ.filter fun v ↦ adjEigenvalues K2 v = (1 : ℝ)).card =
      (Finset.univ.filter fun v ↦ adjEigenvalues K2 v = (-1 : ℝ)).card := by
  have h := coulsonRushbrooke_pairing K2 ({0} : Set (Fin 2)) K2_bipartite
  have hv : K2.adjMatrix ℝ *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
    ext i
    fin_cases i <;> simp [K2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨h.1 ![1, 1] 1 hv, h.2.1 1⟩

/-- Uniform charge density and total electron count on `K_2`. -/
private theorem K2_uniformCharge :
    let U : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • !![1, 1; 1, -1]
    let μ : Fin 2 → ℝ := ![1, -1]
    (∑ i, huckelOccupation (μ i) = (Fintype.card (Fin 2) : ℝ)) ∧
      ∀ r : Fin 2, chargeBondOrderMatrix U μ r r = 1 := by
  intro U μ
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hsq]
  have hA : K2.adjMatrix ℝ = U * Matrix.diagonal μ * Uᵀ := by
    rw [Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K2, U, μ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hsq]
  exact coulsonRushbrooke_uniformCharge K2 ({0} : Set (Fin 2)) U μ K2_bipartite ⟨hU_orth, hA⟩

/-- All three Coulson–Rushbrooke statements on the empty graph `⊥ : SimpleGraph Empty`. -/
private theorem empty_all :
    (∀ lam : ℝ,
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊥ : SimpleGraph Empty) v = lam).card =
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊥ : SimpleGraph Empty) v = -lam).card) ∧
    (∑ i : Empty, huckelOccupation ((0 : Empty → ℝ) i) = (Fintype.card Empty : ℝ)) ∧
    ∃ S : Set Empty, (⊥ : SimpleGraph Empty).IsBipartiteWith S Sᶜ := by
  have hbot : (⊥ : SimpleGraph Empty).IsBipartiteWith ∅ (∅ : Set Empty)ᶜ :=
    ⟨disjoint_compl_right, fun {u _} h ↦ False.elim h⟩
  have hp := coulsonRushbrooke_pairing (⊥ : SimpleGraph Empty) ∅ hbot
  have hu := coulsonRushbrooke_uniformCharge (⊥ : SimpleGraph Empty) ∅ 1 0 hbot
    ⟨one_mem _, by ext i; exact i.elim⟩
  exact ⟨hp.2.1, hu.1, coulsonRushbrooke_converse (⊥ : SimpleGraph Empty) hp.2.1⟩

/-- The `3`-vertex path `P_3` (`0 - 1 - 2`): Hückel pairing on its nonbonding orbital `(1, 0, -1)`.
-/
private def P3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private instance : DecidableRel P3.Adj :=
  inferInstanceAs <| DecidableRel
    (SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)).Adj

private theorem P3_adjMatrix :
    P3.adjMatrix ℝ = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [P3, SimpleGraph.fromRel_adj]

private theorem P3_huckel_pairing (α β : ℝ) :
    (α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • P3.adjMatrix ℝ) *ᵥ
        (Matrix.diagonal (partSign ({0, 2} : Set (Fin 3))) *ᵥ ![1, 0, -1]) =
      (2 * α - α) • (Matrix.diagonal (partSign ({0, 2} : Set (Fin 3))) *ᵥ ![1, 0, -1]) := by
  have hP3 : P3.IsBipartiteWith ({0, 2} : Set (Fin 3)) ({0, 2} : Set (Fin 3))ᶜ := by
    refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [P3]
  have hc : (α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • P3.adjMatrix ℝ) *ᵥ ![1, 0, -1] =
      α • ![1, 0, -1] := by
    rw [P3_adjMatrix]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ((coulsonRushbrooke_pairing P3 {0, 2} hP3).2.2 α β α ![1, 0, -1] hc).1

/-- Contrapositive of `coulsonRushbrooke_converse`: `K_3` is not bipartite, so its adjacency
spectrum is not symmetric about `0`. -/
private theorem K3_spectrum_not_symmetric :
    ∃ lam : ℝ,
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊤ : SimpleGraph (Fin 3)) v = lam).card ≠
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊤ : SimpleGraph (Fin 3)) v = -lam).card := by
  by_contra h
  push Not at h
  obtain ⟨S, hS⟩ := coulsonRushbrooke_converse (⊤ : SimpleGraph (Fin 3)) h
  have h01 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h12 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have h02 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp_all [Set.mem_compl_iff]

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.CoulsonRushbrookePairingTheorem
