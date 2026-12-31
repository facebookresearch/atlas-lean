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
$K_2$, the empty graph, the edgeless $3$-vertex graph, the path $P_3$, the disconnected bipartite
graph $K_2 \sqcup K_2 \sqcup K_1$ (with degenerate eigenspaces mixed by an orthogonal change of
basis and a nonempty zero eigenspace), and $K_3$.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.CoulsonRushbrookePairingTheorem

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory Matrix Polynomial

private abbrev K2 : SimpleGraph (Fin 2) := ⊤

private theorem K2_bipartite : K2.IsBipartiteWith ({0} : Set (Fin 2)) ({0} : Set (Fin 2))ᶜ := by
  refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [K2]

-- Eigenvector and spectrum pairing on `K_2` with `S = {0}`.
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

-- Uniform charge density and total electron count on `K_2`.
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

-- All three Coulson–Rushbrooke statements on the empty graph `⊥ : SimpleGraph Empty`.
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

-- Edgeless `3`-vertex graph: pairing, uniform charge with nonbonding electrons, and converse.
private theorem edgeless3_all :
    (∀ lam : ℝ,
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊥ : SimpleGraph (Fin 3)) v = lam).card =
      (Finset.univ.filter fun v ↦ adjEigenvalues (⊥ : SimpleGraph (Fin 3)) v = -lam).card) ∧
    (∑ i : Fin 3, huckelOccupation ((0 : Fin 3 → ℝ) i) = (Fintype.card (Fin 3) : ℝ)) ∧
    (∀ r : Fin 3, chargeBondOrderMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 r r = 1) ∧
    ∃ S : Set (Fin 3), (⊥ : SimpleGraph (Fin 3)).IsBipartiteWith S Sᶜ := by
  have hbot : (⊥ : SimpleGraph (Fin 3)).IsBipartiteWith ∅ (∅ : Set (Fin 3))ᶜ :=
    ⟨disjoint_compl_right, fun {u _} h ↦ False.elim h⟩
  have hp := coulsonRushbrooke_pairing (⊥ : SimpleGraph (Fin 3)) ∅ hbot
  have hu := coulsonRushbrooke_uniformCharge (⊥ : SimpleGraph (Fin 3)) ∅ 1 0 hbot
    ⟨one_mem _, by ext i j; simp⟩
  exact ⟨hp.2.1, hu.1, hu.2, coulsonRushbrooke_converse (⊥ : SimpleGraph (Fin 3)) hp.2.1⟩

-- The `3`-vertex path `P_3` (`0 - 1 - 2`): Hückel pairing on its nonbonding orbital `(1, 0, -1)`.
private def P3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private instance instP3AdjDecidableRel : DecidableRel P3.Adj :=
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

-- Disconnected bipartite graph `K_2 ⊔ K_2 ⊔ K_1` on `Fin 5`: mixes degenerate `±1` eigenspaces
-- alongside a zero mode, verifying eigenvalue pairing, uniform charge density `1`, and diagonal
-- charge-bond-order pairing.
private def disjointPairPlusIso : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)

private instance instDisjointPairPlusIsoAdjDecidableRel :
    DecidableRel disjointPairPlusIso.Adj :=
  inferInstanceAs <| DecidableRel
    (SimpleGraph.fromRel fun a b : Fin 5 ↦ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)).Adj

private theorem disjointPairPlusIso_bipartite :
    disjointPairPlusIso.IsBipartiteWith ({0, 2} : Set (Fin 5)) ({0, 2} : Set (Fin 5))ᶜ := by
  refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [disjointPairPlusIso]

private theorem disjointPairPlusIso_adjMatrix :
    disjointPairPlusIso.adjMatrix ℝ =
      !![0, 1, 0, 0, 0;
         1, 0, 0, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 0, 0] := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [disjointPairPlusIso, SimpleGraph.fromRel_adj]

private theorem disjointPairPlusIso_uniformCharge_and_pairing :
    let U : Matrix (Fin 5) (Fin 5) ℝ :=
      !![1 / 2,  1 / 2,  1 / 2,  1 / 2, 0;
         1 / 2,  1 / 2, -1 / 2, -1 / 2, 0;
         1 / 2, -1 / 2,  1 / 2, -1 / 2, 0;
         1 / 2, -1 / 2, -1 / 2,  1 / 2, 0;
         0,      0,      0,      0,     1]
    let μ : Fin 5 → ℝ := ![1, 1, -1, -1, 0]
    (∀ lam : ℝ,
      (Finset.univ.filter fun v ↦ adjEigenvalues disjointPairPlusIso v = lam).card =
      (Finset.univ.filter fun v ↦ adjEigenvalues disjointPairPlusIso v = -lam).card) ∧
    (Matrix.diagonal (partSign ({0, 2} : Set (Fin 5))) *
        chargeBondOrderMatrix U μ *
        Matrix.diagonal (partSign ({0, 2} : Set (Fin 5))) =
      2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) - chargeBondOrderMatrix U μ) ∧
    (∑ i, huckelOccupation (μ i) = (Fintype.card (Fin 5) : ℝ)) ∧
    ∀ r : Fin 5, chargeBondOrderMatrix U μ r r = 1 := by
  intro U μ
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 5) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hA : disjointPairPlusIso.adjMatrix ℝ = U * Matrix.diagonal μ * Uᵀ := by
    rw [disjointPairPlusIso_adjMatrix, Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, μ, Matrix.mul_apply, Fin.sum_univ_five] <;>
      norm_num
  have hdiag_conj :
      Matrix.diagonal (partSign ({0, 2} : Set (Fin 5))) *
          chargeBondOrderMatrix U μ *
          Matrix.diagonal (partSign ({0, 2} : Set (Fin 5))) =
        2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) - chargeBondOrderMatrix U μ := by
    have hocc : (fun i : Fin 5 ↦ huckelOccupation (μ i)) = ![2, 2, 0, 0, 1] := by
      funext i
      fin_cases i <;> dsimp [huckelOccupation, μ] <;> norm_num
    have hsign : partSign ({0, 2} : Set (Fin 5)) = ![1, -1, 1, -1, -1] := by
      funext i
      fin_cases i <;> simp [partSign]
    ext i j
    rw [two_smul]
    simp only [chargeBondOrderMatrix, spectralCalculus, hocc, hsign, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_five, U]
    fin_cases i <;> fin_cases j <;> simp
    all_goals norm_num
  have hp := coulsonRushbrooke_pairing disjointPairPlusIso ({0, 2} : Set (Fin 5))
    disjointPairPlusIso_bipartite
  have huc := coulsonRushbrooke_uniformCharge disjointPairPlusIso ({0, 2} : Set (Fin 5))
    U μ disjointPairPlusIso_bipartite ⟨hU_orth, hA⟩
  exact ⟨hp.2.1, hdiag_conj, huc.1, huc.2⟩

-- Contrapositive of `coulsonRushbrooke_converse`: `K_3` is not bipartite, so its adjacency
-- spectrum is not symmetric about `0`.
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
