/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteAdjacencySpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacency spectrum of bipartite simple graphs: tests

Concrete checks of `SimpleGraph.diagonal_bipartiteSign_mul_adjMatrix_mul`,
`SimpleGraph.isBipartiteWith_adjMatrix_pairing`, and
`SimpleGraph.exists_isBipartiteWith_of_adjMatrix_eigenvalues_symm` on $K_2$, the empty graph, the
edgeless $3$-vertex graph, the disconnected bipartite graph $K_2 \sqcup K_2 \sqcup K_1$ (checking
exact eigenvalue multiplicities $2, 2, 1$ and the diagonal pairing identity), and $K_3$.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.BipartiteAdjacencySpectrum

open _root_.SimpleGraph Matrix Polynomial

private abbrev K2 : SimpleGraph (Fin 2) := ⊤

private theorem K2_bipartite : K2.IsBipartiteWith ({0} : Set (Fin 2)) ({0} : Set (Fin 2))ᶜ := by
  refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [K2]

-- Eigenvector pairing, multiplicity symmetry, and `D * A * D = -A` on `K_2`.
private theorem K2_pairing :
    (Matrix.diagonal (bipartiteSign ({0} : Set (Fin 2))) * K2.adjMatrix ℝ *
      Matrix.diagonal (bipartiteSign ({0} : Set (Fin 2))) = -K2.adjMatrix ℝ) ∧
    (K2.adjMatrix ℝ *ᵥ (Matrix.diagonal (bipartiteSign ({0} : Set (Fin 2))) *ᵥ ![1, 1]) =
      (-1 : ℝ) • (Matrix.diagonal (bipartiteSign ({0} : Set (Fin 2))) *ᵥ ![1, 1])) ∧
    (Finset.univ.filter fun v ↦ (K2.isHermitian_adjMatrix ℝ).eigenvalues v = (1 : ℝ)).card =
      (Finset.univ.filter fun v ↦
        (K2.isHermitian_adjMatrix ℝ).eigenvalues v = (-1 : ℝ)).card := by
  have h := isBipartiteWith_adjMatrix_pairing K2 ({0} : Set (Fin 2)) K2_bipartite
  have hv : K2.adjMatrix ℝ *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
    ext i
    fin_cases i <;> simp [K2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨diagonal_bipartiteSign_mul_adjMatrix_mul K2 K2_bipartite, h.1 ![1, 1] 1 hv, h.2 1⟩

-- Pairing and converse on the empty graph `⊥ : SimpleGraph Empty`.
private theorem empty_graph_spectral_pairing :
    (∀ lam : ℝ,
      (Finset.univ.filter fun v ↦
        ((⊥ : SimpleGraph Empty).isHermitian_adjMatrix ℝ).eigenvalues v = lam).card =
      (Finset.univ.filter fun v ↦
        ((⊥ : SimpleGraph Empty).isHermitian_adjMatrix ℝ).eigenvalues v = -lam).card) ∧
    ∃ S : Set Empty, (⊥ : SimpleGraph Empty).IsBipartiteWith S Sᶜ := by
  have hbot : (⊥ : SimpleGraph Empty).IsBipartiteWith ∅ (∅ : Set Empty)ᶜ :=
    ⟨disjoint_compl_right, fun {u _} h ↦ False.elim h⟩
  have hp := isBipartiteWith_adjMatrix_pairing (⊥ : SimpleGraph Empty) ∅ hbot
  exact ⟨hp.2,
    exists_isBipartiteWith_of_adjMatrix_eigenvalues_symm (⊥ : SimpleGraph Empty) hp.2⟩

-- Edgeless `3`-vertex graph: exact zero-eigenvalue multiplicity `3`, pairing, and converse.
private theorem edgeless3_spectral_pairing :
    (Finset.univ.filter fun v ↦
      ((⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).eigenvalues v =
        (0 : ℝ)).card = 3 ∧
    ∃ S : Set (Fin 3), (⊥ : SimpleGraph (Fin 3)).IsBipartiteWith S Sᶜ := by
  have hbot : (⊥ : SimpleGraph (Fin 3)).IsBipartiteWith ∅ (∅ : Set (Fin 3))ᶜ :=
    ⟨disjoint_compl_right, fun {u _} h ↦ False.elim h⟩
  have hmul :
      (Finset.univ.filter fun v ↦
        ((⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).eigenvalues v =
          (0 : ℝ)).card = 3 := by
    let μ := ((⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).eigenvalues
    have hchar : ((⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly = X ^ 3 := by
      have hA : (⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ = 0 := by ext i j; simp
      rw [hA, Matrix.charpoly_zero, Fintype.card_fin]
    have hchar_eq :
        ((⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly = ∏ v : Fin 3, (X - C (μ v)) :=
      ((⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).charpoly_eq
    have hprod : (∏ v : Fin 3, (X - C (μ v))) = ∏ _v : Fin 3, (X - C (0 : ℝ)) := by
      rw [← hchar_eq, hchar]
      simp [Finset.prod_const, Fintype.card_fin]
    have hroots := congrArg Polynomial.roots hprod
    have hr : ∀ f : Fin 3 → ℝ,
        (∏ v : Fin 3, (X - C (f v))).roots = Multiset.map f Finset.univ.val := by
      intro f
      rw [Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
    rw [hr μ, hr (fun _ ↦ (0 : ℝ))] at hroots
    have hcount := congrArg (Multiset.count (0 : ℝ)) hroots
    rw [Multiset.count_map, Multiset.count_map] at hcount
    have hlhs :
        (Multiset.filter (fun v : Fin 3 ↦ (0 : ℝ) = μ v) Finset.univ.val).card =
          (Finset.univ.filter fun v : Fin 3 ↦ μ v = 0).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
    have hrhs :
        (Multiset.filter (fun _ : Fin 3 ↦ (0 : ℝ) = 0) Finset.univ.val).card = 3 := by
      simp
    exact hlhs.symm.trans (hcount.trans hrhs)
  have hp := isBipartiteWith_adjMatrix_pairing (⊥ : SimpleGraph (Fin 3)) ∅ hbot
  exact ⟨hmul,
    exists_isBipartiteWith_of_adjMatrix_eigenvalues_symm (⊥ : SimpleGraph (Fin 3)) hp.2⟩

-- Disconnected bipartite graph `K_2 ⊔ K_2 ⊔ K_1` on `Fin 5`: repeated nonzero eigenvalues
-- `±1` (multiplicity `2` each), nonempty zero eigenspace (`0` with multiplicity `1`), and
-- diagonal pairing `D * A * D = -A`.
private def disjointPairPlusIso : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)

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

private theorem disjointPairPlusIso_pairing_and_multiplicities :
    (Matrix.diagonal (bipartiteSign ({0, 2} : Set (Fin 5))) *
        disjointPairPlusIso.adjMatrix ℝ *
        Matrix.diagonal (bipartiteSign ({0, 2} : Set (Fin 5))) =
      -disjointPairPlusIso.adjMatrix ℝ) ∧
    (Finset.univ.filter fun v ↦
      (disjointPairPlusIso.isHermitian_adjMatrix ℝ).eigenvalues v = (1 : ℝ)).card = 2 ∧
    (Finset.univ.filter fun v ↦
      (disjointPairPlusIso.isHermitian_adjMatrix ℝ).eigenvalues v = (-1 : ℝ)).card = 2 ∧
    (Finset.univ.filter fun v ↦
      (disjointPairPlusIso.isHermitian_adjMatrix ℝ).eigenvalues v = (0 : ℝ)).card = 1 := by
  let U : Matrix (Fin 5) (Fin 5) ℝ :=
    !![1 / 2,  1 / 2,  1 / 2,  1 / 2, 0;
       1 / 2,  1 / 2, -1 / 2, -1 / 2, 0;
       1 / 2, -1 / 2,  1 / 2, -1 / 2, 0;
       1 / 2, -1 / 2, -1 / 2,  1 / 2, 0;
       0,      0,      0,      0,     1]
  let ν : Fin 5 → ℝ := ![1, 1, -1, -1, 0]
  have hUTU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hA : disjointPairPlusIso.adjMatrix ℝ = U * Matrix.diagonal ν * Uᵀ := by
    rw [disjointPairPlusIso_adjMatrix, Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, ν, Matrix.mul_apply, Fin.sum_univ_five] <;>
      norm_num
  let μ := (disjointPairPlusIso.isHermitian_adjMatrix ℝ).eigenvalues
  have hchar : (disjointPairPlusIso.adjMatrix ℝ).charpoly = ∏ i : Fin 5, (X - C (ν i)) := by
    rw [hA, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUTU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hchar_eq : (disjointPairPlusIso.adjMatrix ℝ).charpoly = ∏ v : Fin 5, (X - C (μ v)) :=
    (disjointPairPlusIso.isHermitian_adjMatrix ℝ).charpoly_eq
  have hprods : (∏ v : Fin 5, (X - C (μ v))) = ∏ i : Fin 5, (X - C (ν i)) := by
    rw [← hchar_eq, hchar]
  have hroots := congrArg Polynomial.roots hprods
  have hr : ∀ f : Fin 5 → ℝ,
      (∏ v : Fin 5, (X - C (f v))).roots = Multiset.map f Finset.univ.val := by
    intro f
    rw [Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  rw [hr μ, hr ν] at hroots
  have hcount : ∀ lam : ℝ,
      (Finset.univ.filter fun v : Fin 5 ↦ μ v = lam).card =
        (Finset.univ.filter fun i : Fin 5 ↦ ν i = lam).card := by
    intro lam
    have hc := congrArg (Multiset.count lam) hroots
    rw [Multiset.count_map, Multiset.count_map] at hc
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using hc
  have h1 : (Finset.univ.filter fun i : Fin 5 ↦ ν i = 1) = ({0, 1} : Finset (Fin 5)) := by
    ext i
    fin_cases i <;> simp [ν] <;> norm_num
  have hm1 : (Finset.univ.filter fun i : Fin 5 ↦ ν i = -1) = ({2, 3} : Finset (Fin 5)) := by
    ext i
    fin_cases i <;> simp [ν] <;> norm_num
  have h0 : (Finset.univ.filter fun i : Fin 5 ↦ ν i = 0) = ({4} : Finset (Fin 5)) := by
    ext i
    fin_cases i <;> simp [ν]
  refine ⟨diagonal_bipartiteSign_mul_adjMatrix_mul _ disjointPairPlusIso_bipartite, ?_, ?_, ?_⟩
  · rw [hcount 1, h1, Finset.card_pair (by decide)]
  · rw [hcount (-1), hm1, Finset.card_pair (by decide)]
  · rw [hcount 0, h0, Finset.card_singleton]

-- Contrapositive on `K_3`: not bipartite, so the adjacency spectrum is not symmetric about `0`.
private theorem K3_spectrum_not_symmetric :
    ∃ lam : ℝ,
      (Finset.univ.filter fun v ↦
        ((⊤ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).eigenvalues v = lam).card ≠
      (Finset.univ.filter fun v ↦
        ((⊤ : SimpleGraph (Fin 3)).isHermitian_adjMatrix ℝ).eigenvalues v = -lam).card := by
  by_contra h
  push Not at h
  obtain ⟨S, hS⟩ :=
    exists_isBipartiteWith_of_adjMatrix_eigenvalues_symm (⊤ : SimpleGraph (Fin 3)) h
  have h01 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h12 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have h02 := hS.mem_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp_all [Set.mem_compl_iff]

end MathlibExtTest.Combinatorics.SimpleGraph.BipartiteAdjacencySpectrum
