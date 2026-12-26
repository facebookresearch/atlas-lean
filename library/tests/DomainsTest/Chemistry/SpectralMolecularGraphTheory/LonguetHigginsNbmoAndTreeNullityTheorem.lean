/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullityTheorem
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Longuet-Higgins nonbonding-orbital bound and the nullity of forests: tests

Concrete tests on the empty graph, the four-vertex path `P_4`, the four-vertex star `K_{1,3}`,
a three-vertex disconnected forest `P_2 ⊔ K_1`, and the sharpness witnesses `C_4` and `K_3`.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullity

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- Bounds and forest nullity on the empty graph `⊥ : SimpleGraph Empty`. -/
private theorem empty_nullity :
    (Fintype.card Empty : ℤ) - 2 * (matchingNumber (⊥ : SimpleGraph Empty) : ℤ) ≤
      (nullity (⊥ : SimpleGraph Empty) : ℤ) ∧
    (nullity (⊥ : SimpleGraph Empty) : ℤ) =
      (Fintype.card Empty : ℤ) - 2 * (matchingNumber (⊥ : SimpleGraph Empty) : ℤ) ∧
    ((⊥ : SimpleGraph Empty).adjMatrix ℝ).det ≠ 0 := by
  have hbot : (⊥ : SimpleGraph Empty).IsBipartiteWith
      ((∅ : Finset Empty) : Set Empty) ((∅ : Finset Empty) : Set Empty)ᶜ :=
    ⟨disjoint_compl_right, fun {u _} h ↦ False.elim h⟩
  have hge := (longuetHiggins_nullity_ge (⊥ : SimpleGraph Empty) ∅ hbot).1
  have hfor := (forest_nullity_eq (⊥ : SimpleGraph Empty)).1 SimpleGraph.isAcyclic_bot
  have hdet : ((⊥ : SimpleGraph Empty).adjMatrix ℝ).det ≠ 0 := by
    simp [Matrix.det_isEmpty]
  exact ⟨hge, hfor, hdet⟩

/-- Balanced `4`-vertex path `P_4`: `det ≠ 0`, `nullity = 0`, `matchingNumber = 2`,
and existence of a perfect matching. -/
private theorem P4_forest_and_matching :
    (SimpleGraph.pathGraph 4).IsTree ∧
    ((SimpleGraph.pathGraph 4).adjMatrix ℝ).det ≠ 0 ∧
    (∃ M : (SimpleGraph.pathGraph 4).Subgraph, M.IsPerfectMatching) ∧
    nullity (SimpleGraph.pathGraph 4) = 0 ∧
    matchingNumber (SimpleGraph.pathGraph 4) = 2 := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  let B : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, -1; 1, 0, 0, 0; 0, 0, 0, 1; -1, 0, 1, 0]
  have hBA : B * (SimpleGraph.pathGraph 4).adjMatrix ℝ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj]
  have hdet : ((SimpleGraph.pathGraph 4).adjMatrix ℝ).det ≠ 0 := by
    have hmul : B.det * ((SimpleGraph.pathGraph 4).adjMatrix ℝ).det = 1 := by
      rw [← Matrix.det_mul, hBA, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hmul
  obtain ⟨hperf, -⟩ := (forest_nullity_eq (SimpleGraph.pathGraph 4)).2 hT
  obtain ⟨M, hM⟩ := hperf.mp hdet
  have hfor := (forest_nullity_eq (SimpleGraph.pathGraph 4)).1 hT.isAcyclic
  rw [Fintype.card_fin] at hfor
  have h_nu : matchingNumber (SimpleGraph.pathGraph 4) = 2 := by
    have hge2 : 2 ≤ matchingNumber (SimpleGraph.pathGraph 4) := by
      let P4m : (SimpleGraph.pathGraph 4).Subgraph :=
        { verts := Set.univ
          Adj := fun a b ↦
            (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
          adj_sub := fun {a b} h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [SimpleGraph.pathGraph_adj]
          edge_vert := fun _ ↦ Set.mem_univ _
          symm :=
            { symm := fun {a b} h ↦ by
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  simp [h1, h2] } }
      have hP4m : P4m.IsMatching := fun v _ ↦ by
        fin_cases v
        · exact ⟨1, by simp [P4m], fun y hy ↦ by fin_cases y <;> simp_all [P4m]⟩
        · exact ⟨0, by simp [P4m], fun y hy ↦ by fin_cases y <;> simp_all [P4m]⟩
        · exact ⟨3, by simp [P4m], fun y hy ↦ by fin_cases y <;> simp_all [P4m]⟩
        · exact ⟨2, by simp [P4m], fun y hy ↦ by fin_cases y <;> simp_all [P4m]⟩
      have he4 : P4m.edgeSet = {s(0, 1), s(2, 3)} := by
        ext e; induction e using Sym2.ind with | _ a b
        fin_cases a <;> fin_cases b <;> simp [P4m, Sym2.eq_swap]
      refine le_csSup ⟨Fintype.card (Sym2 (Fin 4)), ?_⟩
        ⟨P4m, hP4m, by rw [he4, Set.ncard_pair (by decide)]⟩
      rintro _ ⟨N, -, rfl⟩
      have h := Set.ncard_le_ncard (Set.subset_univ N.edgeSet) (Set.toFinite Set.univ)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    have hnu_le : matchingNumber (SimpleGraph.pathGraph 4) ≤ 2 := by
      have : (0 : ℤ) ≤ (nullity (SimpleGraph.pathGraph 4) : ℤ) := Int.natCast_nonneg _
      omega
    omega
  have hnull : nullity (SimpleGraph.pathGraph 4) = 0 := by omega
  exact ⟨hT, hdet, ⟨M, hM⟩, hnull, h_nu⟩

/-- Unbalanced star `K_{1,3}` on `Fin 4`: `longuetHiggins_nullity_ge` gives `2 ≤ nullity`,
and `forest_nullity_eq` gives exact equality `nullity = 2`. -/
private theorem star4_nullity :
    2 ≤ nullity (SimpleGraph.starGraph (0 : Fin 4)) ∧
    nullity (SimpleGraph.starGraph (0 : Fin 4)) = 2 ∧
    matchingNumber (SimpleGraph.starGraph (0 : Fin 4)) = 1 := by
  let S : Finset (Fin 4) := {0}
  have hbip : (SimpleGraph.starGraph (0 : Fin 4)).IsBipartiteWith (S : Set (Fin 4))
      (S : Set (Fin 4))ᶜ := by
    refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [S, SimpleGraph.starGraph_adj]
  have hge := (longuetHiggins_nullity_ge (SimpleGraph.starGraph (0 : Fin 4)) S hbip).2
  have hlow := (longuetHiggins_nullity_ge (SimpleGraph.starGraph (0 : Fin 4)) S hbip).1
  have hS1 : S.card = 1 := by decide
  have hS2 : Sᶜ.card = 3 := by decide
  rw [hS1, hS2, Fintype.card_fin] at hge
  rw [Fintype.card_fin] at hlow
  have hnu_le : matchingNumber (SimpleGraph.starGraph (0 : Fin 4)) ≤ 1 := by
    norm_num at hge
    omega
  have hfor := (forest_nullity_eq (SimpleGraph.starGraph (0 : Fin 4))).1
    (SimpleGraph.isTree_starGraph 0).isAcyclic
  rw [Fintype.card_fin] at hfor
  have hadj : (SimpleGraph.starGraph (0 : Fin 4)).Adj 0 1 := by simp [SimpleGraph.starGraph_adj]
  let M1 := (SimpleGraph.starGraph (0 : Fin 4)).subgraphOfAdj hadj
  have hM1 : M1.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj
  have he1 : M1.edgeSet = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ a b
    fin_cases a <;> fin_cases b <;> simp [M1, Sym2.eq_swap]
  have hnu_ge : 1 ≤ matchingNumber (SimpleGraph.starGraph (0 : Fin 4)) := by
    refine le_csSup ⟨Fintype.card (Sym2 (Fin 4)), ?_⟩
      ⟨M1, hM1, by rw [he1, Set.ncard_singleton]⟩
    rintro _ ⟨N, -, rfl⟩
    have h := Set.ncard_le_ncard (Set.subset_univ N.edgeSet) (Set.toFinite Set.univ)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hnu : matchingNumber (SimpleGraph.starGraph (0 : Fin 4)) = 1 := by omega
  omega

/-- Disconnected `3`-vertex forest `P_2 ⊔ K_1`: `nullity = 1`. -/
private theorem forest3_nullity :
    nullity (SimpleGraph.fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1) = 1 := by
  let F := SimpleGraph.fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1
  have hF : F.IsAcyclic := by
    refine (SimpleGraph.isAcyclic_pathGraph 3).anti fun a b h ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp_all [F, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  have hfor := (forest_nullity_eq F).1 hF
  rw [Fintype.card_fin] at hfor
  have hadj : F.Adj 0 1 := by simp [F, SimpleGraph.fromRel_adj]
  have hnu_ge : 1 ≤ matchingNumber F := by
    let M1 := F.subgraphOfAdj hadj
    have hM1 : M1.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj
    have he1 : M1.edgeSet = {s(0, 1)} := by
      ext e; induction e using Sym2.ind with | _ a b
      fin_cases a <;> fin_cases b <;> simp [M1, Sym2.eq_swap]
    refine le_csSup ⟨Fintype.card (Sym2 (Fin 3)), ?_⟩
      ⟨M1, hM1, by rw [he1, Set.ncard_singleton]⟩
    rintro _ ⟨N, -, rfl⟩
    have h := Set.ncard_le_ncard (Set.subset_univ N.edgeSet) (Set.toFinite Set.univ)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hbip : F.IsBipartiteWith (({0} : Finset (Fin 3)) : Set (Fin 3))
      (({0} : Finset (Fin 3)) : Set (Fin 3))ᶜ := by
    refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [F, SimpleGraph.fromRel_adj]
  have hge := (longuetHiggins_nullity_ge F {0} hbip).2
  have hS1 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have hS2 : ({0} : Finset (Fin 3))ᶜ.card = 2 := by decide
  rw [hS1, hS2, Fintype.card_fin] at hge
  norm_num at hge
  change nullity F = 1
  omega

/-- Direct sanity check of `nullity_hypotheses_needed`. -/
private theorem check_hypotheses_needed :
    matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
    matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0 :=
  nullity_hypotheses_needed.2.2

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullity
