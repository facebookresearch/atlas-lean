/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ReducedCoordinates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for reduced coordinates

The two-metabolite network has one nonzero stoichiometric direction and one conserved
sum. Tests exercise its reduced matrix, affine class, flux kernel, dynamics, and changes
of bases, together with zero rank and the absence of pools.

## Main results

The examples use `DomainsTest.Biology.Dynamics.ReducedCoordinates.net`,
`DomainsTest.Biology.Dynamics.ReducedCoordinates.link`, and
`DomainsTest.Biology.Dynamics.ReducedCoordinates.pools`, with presentation
`DomainsTest.Biology.Dynamics.ReducedCoordinates.presentation` and rank
`DomainsTest.Biology.Dynamics.ReducedCoordinates.rank_net`.
`DomainsTest.Biology.Dynamics.ReducedCoordinates.scaled_presentation` rescales both bases.

Source: K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes,
"Towards a genome-scale kinetic model of cellular metabolism", BMC Systems Biology 4
(2010), article 6, doi:10.1186/1752-0509-4-6, Methods, "Control analysis", equations
(5)–(7) and the paragraph after equation (11).
-/

namespace DomainsTest.Biology.Dynamics.ReducedCoordinates

open Matrix MeasureTheory WantedExt.Biology.ReducedCoordinatesWanted

private def net : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

private def link : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

private def pools : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private theorem presentation : IsConservedPoolPresentation net link pools := by
  have hB : LinearIndependent ℝ link.col := by
    rw [← Matrix.mulVec_injective_iff]
    intro x y h
    ext i
    fin_cases i
    simpa [link, Matrix.mulVec, dotProduct] using congrFun h 0
  have hBN : LinearMap.range link.mulVecLin = LinearMap.range net.mulVecLin := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨![z 0, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [net, link, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
    · rintro ⟨v, rfl⟩
      refine ⟨![v 0 - v 1], ?_⟩
      ext i
      fin_cases i <;>
        simp [net, link, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm]
  have hL : LinearIndependent ℝ pools.row := by
    rw [← Matrix.col_transpose pools, ← Matrix.mulVec_injective_iff]
    intro x y h
    ext i
    fin_cases i
    simpa [pools, Matrix.mulVec, dotProduct] using congrFun h 0
  refine ⟨hB, by rw [← Matrix.range_mulVecLin, hBN], hL, ?_⟩
  rw [← Matrix.col_transpose pools, ← Matrix.range_mulVecLin]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change net.transpose *ᵥ (pools.transpose *ᵥ z) = 0
    ext i
    fin_cases i <;> simp [net, pools, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hx
    change net.transpose *ᵥ x = 0 at hx
    have h01 : x 0 = x 1 := by
      have h := congrFun hx 0
      simpa [net, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ← sub_eq_add_neg, sub_eq_zero] using h
    refine ⟨![x 0], ?_⟩
    ext i
    fin_cases i <;> simp [pools, Matrix.mulVec, dotProduct, h01]

private theorem rank_net : net.rank = 1 := by
  have ht : LinearIndependent ℝ link.transpose.row := by
    simpa only [Matrix.row_transpose] using presentation.1
  have hB : link.rank = 1 := by
    simpa only [Matrix.rank_transpose, Fintype.card_fin] using ht.rank_matrix
  rw [← Matrix.finrank_range_mulVecLin]
  rw [← presentation.2.1, ← Matrix.range_mulVecLin]
  exact (Matrix.finrank_range_mulVecLin link).trans hB

example : ∃ NR : Matrix (Fin 1) (Fin 2) ℝ,
    NR = !![1, -1] ∧ NR.rank = 1 ∧ net = link * NR := by
  obtain ⟨NR, hN, hu, hr, _⟩ := exists_reduced_stoichiometric_matrix
    net 1 1 rank_net (by decide) link pools presentation
  have he : net = link * (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [net, link, Matrix.mul_apply]
  exact ⟨NR, (hu _ he).symm, hr, hN⟩

example : ∃ f : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ),
    (∀ z, f z = ![3, 4] + link *ᵥ z) ∧
    Set.BijOn f Set.univ {s | s 0 + s 1 = 7} := by
  obtain ⟨NR, _, _, _, _, _, _, hc, _⟩ := exists_reduced_stoichiometric_matrix
    net 1 1 rank_net (by decide) link pools presentation
  obtain ⟨f, hf, hb⟩ := (hc ![3, 4]).1
  refine ⟨f, hf, ?_⟩
  have he : {s | pools *ᵥ s = pools *ᵥ ![3, 4]} = {s | s 0 + s 1 = 7} := by
    ext s
    norm_num [pools, dotProduct, Fin.sum_univ_two, funext_iff]
  rwa [he] at hb

example : net *ᵥ ![2, 2] = 0 ∧ net *ᵥ ![2, 1] ≠ 0 := by
  obtain ⟨NR, hN, hu, _, _, _, _, _, hk, _⟩ := exists_reduced_stoichiometric_matrix
    net 1 1 rank_net (by decide) link pools presentation
  have he : net = link * (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [net, link, Matrix.mul_apply]
  have hNR := (hu _ he).symm
  rw [hNR] at hk
  constructor
  · apply (hk _).mpr
    ext i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun ((hk _).mp h) 0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

private theorem scaled_presentation :
    IsConservedPoolPresentation net ((2 : ℝ) • link) ((3 : ℝ) • pools) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.col_smul] using
      presentation.1.units_smul (fun _ => Units.mk0 (2 : ℝ) (by norm_num))
  · rw [← Matrix.range_mulVecLin]
    change LinearMap.range (Matrix.toLin' ((2 : ℝ) • link)) =
      LinearMap.range net.mulVecLin
    rw [map_smul, LinearMap.range_smul _ _ (by norm_num), Matrix.range_toLin']
    exact presentation.2.1
  · simpa [Matrix.row_smul] using
      presentation.2.2.1.units_smul (fun _ => Units.mk0 (3 : ℝ) (by norm_num))
  · rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin, Matrix.transpose_smul]
    change LinearMap.range (Matrix.toLin' ((3 : ℝ) • pools.transpose)) =
      LinearMap.ker net.transpose.mulVecLin
    rw [map_smul, LinearMap.range_smul _ _ (by norm_num), Matrix.range_toLin',
      Matrix.col_transpose]
    exact presentation.2.2.2

example : ∃ P Q : Matrix (Fin 1) (Fin 1) ℝ,
    IsUnit P ∧ IsUnit Q ∧ P = !![2] ∧ Q = !![3] ∧
    (!![1 / 2, -1 / 2] : Matrix (Fin 1) (Fin 2) ℝ) = P⁻¹ * (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) ∧
    ((3 : ℝ) • pools) *ᵥ ![3, 4] = Q *ᵥ (pools *ᵥ ![3, 4]) ∧
    {s | ((3 : ℝ) • pools) *ᵥ s = ((3 : ℝ) • pools) *ᵥ ![3, 4]} =
      {s | pools *ᵥ s = pools *ᵥ ![3, 4]} := by
  obtain ⟨NR, _, hu, _, _, _, _, _, _, _, _, hchange, _⟩ :=
    exists_reduced_stoichiometric_matrix net 1 1 rank_net (by decide) link pools presentation
  have he : net = link * (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [net, link, Matrix.mul_apply]
  have hNR := (hu _ he).symm
  obtain ⟨P, Q, hP, hQ, hBP, ht, hLQ, htot⟩ :=
    hchange ((2 : ℝ) • link) ((3 : ℝ) • pools) scaled_presentation
  refine ⟨P, Q, hP, hQ, ?_, ?_, ?_, (htot ![3, 4]).1, (htot ![3, 4]).2⟩
  · have h := congrFun (congrFun hBP 0) 0
    ext i j
    fin_cases i
    fin_cases j
    simpa [link, Matrix.mul_apply] using h.symm
  · have h := congrFun (congrFun hLQ 0) 0
    ext i j
    fin_cases i
    fin_cases j
    simpa [pools, Matrix.mul_apply] using h.symm
  · rw [← hNR]
    apply ht
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [net, link, Matrix.mul_apply]

example (s : ℝ → Fin 2 → ℝ)
    (hs : AbsolutelyContinuousOnInterval s 0 2)
    (hode : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 2),
      HasDerivAt s (net *ᵥ ![1, 0]) t)
    (hstart : s 0 = ![3, 4]) : ∀ t ∈ Set.Icc (0 : ℝ) 2, s t 0 + s t 1 = 7 := by
  obtain ⟨NR, _, _, _, _, _, _, _, _, _, hdyn, _⟩ :=
    exists_reduced_stoichiometric_matrix net 1 1 rank_net (by decide) link pools presentation
  intro t ht
  have h := congrFun (hdyn 0 2 s (fun _ => ![1, 0]) (by norm_num) hs hode t ht) 0
  rw [hstart] at h
  have h7 : (3 : ℝ) + 4 = 7 := by norm_num
  simpa [pools, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h7] using h

example : (∀ t ∈ Set.Icc (0 : ℝ) 2, (3 + t) + (4 - t) = 7) ∧
    (![3 + (0 : ℝ), 4 - 0] : Fin 2 → ℝ) ≠ ![3 + 2, 4 - 2] := by
  obtain ⟨NR, _, _, _, _, _, _, _, _, _, hdyn, _⟩ :=
    exists_reduced_stoichiometric_matrix net 1 1 rank_net (by decide) link pools presentation
  have hs : AbsolutelyContinuousOnInterval (fun t : ℝ => ![3 + t, 4 - t]) 0 2 := by
    have hc : ContDiff ℝ 1 (fun t : ℝ => ![3 + t, 4 - t]) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact contDiff_const.add contDiff_id
      · exact contDiff_const.sub contDiff_id
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ![3 + t, 4 - t]) (net *ᵥ ![1, 0]) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [net, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_def] using
        (hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_id t)
    · simpa [net, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_def] using
        (hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)
  constructor
  · intro t ht
    have h := congrFun (hdyn 0 2 (fun t => ![3 + t, 4 - t]) (fun _ => ![1, 0])
      (by norm_num) hs (Filter.Eventually.of_forall hd) t ht) 0
    convert h using 1 <;> norm_num [pools, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

example : {s : Fin 2 → ℝ | (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ s =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![3, 4]} = {![3, 4]} := by
  have hpres : IsConservedPoolPresentation (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨linearIndependent_empty_type, ?_,
      Matrix.linearIndependent_rows_of_isUnit isUnit_one, ?_⟩
    · simp
    · rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
      simp
  obtain ⟨NR, _, _, _, _, _, _, _, _, _, _, _, hzero, _⟩ :=
    exists_reduced_stoichiometric_matrix (0 : Matrix (Fin 2) (Fin 2) ℝ)
      0 2 (by simp) (by decide) 0 1 hpres
  exact (hzero rfl).2 ![3, 4]

example : Function.Bijective (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin := by
  have hpres : IsConservedPoolPresentation (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 0) (Fin 2) ℝ) := by
    refine ⟨Matrix.linearIndependent_cols_of_isUnit isUnit_one,
      (Matrix.range_mulVecLin _).symm, linearIndependent_empty_type, ?_⟩
    simp
  obtain ⟨NR, _, _, _, _, _, _, _, _, _, _, _, _, hzero⟩ :=
    exists_reduced_stoichiometric_matrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      2 0 (by simp) (by decide) 1 0 hpres
  exact (hzero rfl).2

end DomainsTest.Biology.Dynamics.ReducedCoordinates
