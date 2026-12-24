/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.LogAffineMLEReactionNetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the log-affine reaction network

Most tests use the Hardy–Weinberg model: the design matrix with rows `(0, 1, 2)` and `(2, 1, 0)`,
the scaling vector `(1, 2, 1)` and `Λ = {(1, -2, 1)}`. The last test uses the one-row matrix
`(1, 1)` and `Λ = {(1, -1), (-1, 1)}`.
-/

namespace DomainsTest.Biology.Dynamics.LogAffineMLEReactionNetwork

open Domains.Biology.Dynamics.LogAffineMLE MathlibExt.Biology.Dynamics.ComplexBalanced Matrix

private def hwA : Matrix (Fin 2) (Fin 3) ℤ := !![0, 1, 2; 2, 1, 0]

private noncomputable def hwc : Fin 3 → ℝ := ![1, 2, 1]

private def hwγ : Fin 3 → ℤ := ![1, -2, 1]

private def hwΛ : Finset (Fin 3 → ℤ) := {hwγ}

private theorem hwc_pos : ∀ j, 0 < hwc j := fun j => by fin_cases j <;> norm_num [hwc]

private theorem hw_ker : ∀ γ ∈ hwΛ, hwA *ᵥ γ = 0 := by
  intro γ hγ
  rw [hwΛ, Finset.mem_singleton] at hγ
  subst hγ
  funext i
  fin_cases i <;> rfl

private theorem hw_span : LinearMap.ker (hwA.map ((↑) : ℤ → ℝ)).mulVecLin ≤
    Submodule.span ℝ ((fun γ : Fin 3 → ℤ => fun j => (γ j : ℝ)) '' (hwΛ : Set (Fin 3 → ℤ))) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [hwA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
  have hv' : v = v 0 • fun j => (hwγ j : ℝ) := by
    funext j
    fin_cases j <;> simp [hwγ] <;> linarith
  rw [hv']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hwγ, by simp [hwΛ], rfl⟩)

-- The vector field at `x` is `(x 1 ^ 2 - 4 x 0 x 2) • (1, -2, 1)`, coordinates indexed from `0`.
example (x : Fin 3 → ℝ) :
    (logAffineNetwork hwΛ).massActionField (logAffineRates hwΛ hwc) x =
      (x 1 ^ 2 - 4 * (x 0 * x 2)) • fun j => (hwγ j : ℝ) := by
  rw [massActionField_logAffineNetwork, hwΛ, Finset.sum_singleton]
  congr 1
  simp [Fin.prod_univ_three, hwc, hwγ]
  norm_num

-- The system is detailed balanced.
example : Domains.Biology.Dynamics.ComplexDetailedBalance.IsDetailedBalanced
    (logAffineNetwork hwΛ).src (logAffineRateMatrix hwΛ hwc) :=
  isDetailedBalanced_logAffineRateMatrix hwΛ hwc_pos

-- The stoichiometric subspace is the real kernel of the design matrix.
example : (logAffineNetwork hwΛ).stoichiometricSubspace =
    LinearMap.ker (hwA.map ((↑) : ℤ → ℝ)).mulVecLin :=
  stoichiometricSubspace_logAffineNetwork hw_ker hw_span

-- `(1/4, 1/2, 1/4)` has positive entries and is a zero of the vector field.
example : (∀ j, 0 < (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) j) ∧
    (logAffineNetwork hwΛ).massActionField (logAffineRates hwΛ hwc) ![1 / 4, 1 / 2, 1 / 4] = 0 := by
  -- it lies in the scaled toric variety, with `t = (1/2, 1/2)`
  have h : (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∈ scaledToricVariety hwA hwc := by
    refine ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, funext fun j => ?_⟩
    fin_cases j <;> norm_num [hwA, hwc, Fin.prod_univ_two]
  rw [← positiveSteadyStates_logAffineNetwork hwc_pos hw_ker hw_span] at h
  exact h

private theorem hw_mem_model : (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∈ logAffineModel hwA hwc := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  refine ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num, ?_⟩
  have hrow : (fun j => Real.log ((![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) j) - Real.log (hwc j)) =
      (-Real.log 2) • (fun j => (hwA 0 j : ℝ)) + (-Real.log 2) • fun j => (hwA 1 j : ℝ) := by
    funext j
    fin_cases j <;> simp [hwA, hwc, h4, one_div, Real.log_inv] <;> ring
  rw [hrow]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

-- For the counts `u = (1, 1, 1)` the only maximum likelihood estimate is `(1/4, 1/2, 1/4)`.
example (q : Fin 3 → ℝ) :
    IsMLE (logAffineModel hwA hwc) ![1, 1, 1] q ↔ q = ![1 / 4, 1 / 2, 1 / 4] := by
  refine isMLE_logAffineModel_iff (fun j => by fin_cases j <;> norm_num)
    (fun h => by simpa using congrFun h 0) hw_mem_model ?_ q
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  fin_cases i <;> norm_num [hwA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

-- The undirected reaction graph has cycle rank `0` and the deficiency is `0`.
example : StatMech.Lattice.nullity (logAffineNetwork hwΛ).linkageGraph = 0 ∧
    (logAffineNetwork hwΛ).deficiency = 0 := by
  refine deficiency_logAffineNetwork_eq_zero hw_ker hw_span ?_
  have hsub : Subsingleton hwΛ := ⟨fun a b =>
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have hsum := congrFun hg 0
  rw [Fintype.sum_subsingleton _ i] at hsum
  have hi : (i : Fin 3 → ℤ) = hwγ := Finset.mem_singleton.mp i.2
  simpa [hi, hwγ] using hsum

private def oppA : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]

private def oppΛ : Finset (Fin 2 → ℤ) := {![1, -1], ![-1, 1]}

private theorem opp_ker : ∀ γ ∈ oppΛ, oppA *ᵥ γ = 0 := by
  intro γ hγ
  simp only [oppΛ, Finset.mem_insert, Finset.mem_singleton] at hγ
  rcases hγ with rfl | rfl <;>
  · funext i
    fin_cases i
    simp [oppA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem opp_span : LinearMap.ker (oppA.map ((↑) : ℤ → ℝ)).mulVecLin ≤
    Submodule.span ℝ ((fun γ : Fin 2 → ℤ => fun j => (γ j : ℝ)) '' (oppΛ : Set (Fin 2 → ℤ))) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have h0 := congrFun hv 0
  simp [oppA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hv' : v = v 0 • fun j => ((![1, -1] : Fin 2 → ℤ) j : ℝ) := by
    funext j
    fin_cases j <;> simp
    linarith
  rw [hv']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨![1, -1], by simp [oppΛ], rfl⟩)

private theorem opp_complexes :
    (logAffineNetwork oppΛ).complexes ⊆ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ)) := by
  rintro y (⟨⟨⟨γ, hγ⟩, b⟩, rfl⟩ | ⟨⟨⟨γ, hγ⟩, b⟩, rfl⟩) <;>
  · simp only [oppΛ, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> cases b <;>
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
      simp [logAffineNetwork]

private theorem opp_edges : (logAffineNetwork oppΛ).linkageGraph.edgeSet.ncard ≤ 1 := by
  classical
  have hV : Nat.card (logAffineNetwork oppΛ).complexes ≤ 2 := by
    rw [Nat.card_coe_set_eq]
    calc (logAffineNetwork oppΛ).complexes.ncard
        ≤ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ)).ncard :=
          Set.ncard_le_ncard opp_complexes (Set.toFinite _)
      _ ≤ ({![0, 1]} : Set (Fin 2 → ℕ)).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]
  have : Fintype (logAffineNetwork oppΛ).complexes := Fintype.ofFinite _
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  calc (logAffineNetwork oppΛ).linkageGraph.edgeFinset.card
      ≤ (Fintype.card (logAffineNetwork oppΛ).complexes).choose 2 :=
        SimpleGraph.card_edgeFinset_le_card_choose_two
    _ ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 (by rwa [← Nat.card_eq_fintype_card])
    _ = 1 := rfl

-- For the one-row matrix `(1, 1)` and `Λ = {(1, -1), (-1, 1)}`, which contains a vector together
-- with its negative, the deficiency differs from `|Λ| - r - dim ker A`.
example : (logAffineNetwork oppΛ).deficiency ≠ (oppΛ.card : ℤ) -
    StatMech.Lattice.nullity (logAffineNetwork oppΛ).linkageGraph -
    Module.finrank ℝ (LinearMap.ker (oppA.map ((↑) : ℤ → ℝ)).mulVecLin) := by
  have hS := stoichiometricSubspace_logAffineNetwork opp_ker opp_span
  have hle := StatMech.Lattice.card_le_edgeSet_add_components (logAffineNetwork oppΛ).linkageGraph
  have hE := opp_edges
  have hcard : oppΛ.card = 2 := Finset.card_pair (by decide)
  rw [ReactionNetwork.deficiency, ReactionNetwork.numLinkageClasses, StatMech.Lattice.nullity, hS,
    hcard]
  omega

end DomainsTest.Biology.Dynamics.LogAffineMLEReactionNetwork
