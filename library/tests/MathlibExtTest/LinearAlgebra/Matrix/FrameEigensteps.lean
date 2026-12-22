/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FrameEigensteps
import Mathlib.Tactic

noncomputable section
namespace FrameEigenstepsTest
open Matrix Matrix.FrameEigensteps Polynomial Finset Complex
open scoped BigOperators Matrix Polynomial ComplexConjugate

private abbrev basis2 : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]

private abbrev tab : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1]]

private lemma basisOK : Admissible ![1, 1] ![1, 1] tab := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j le; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j le; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> rfl
  · rfl
  · intro k; constructor
    · intro i; fin_cases k <;> fin_cases i <;> norm_num [tab]
    · intro i j lt; fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [tab] at *
  · intro k; fin_cases k <;> norm_num [tab, Fin.sum_univ_two]

private lemma basisRows (k : Fin 3) : (partialOperator basis2 k.val).charpoly =
    ∏ i, (X - C (tab k i : ℂ)) := by
  have op : partialOperator basis2 k.val = diagonal (fun i ↦ (tab k i : ℂ)) := by
    apply Matrix.ext; intro i j; unfold partialOperator; rw [sum_filter]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, basis2, vecMulVec,
      tab, diagonal]
  rw [op, charpoly_diagonal]

example : ∀ i : Fin 2, ∀ h : (partialOperator basis2 i.val).IsHermitian,
    ∀ θ ∈ univ.image (tab i.castSucc), projectionEnergy h (basis2 i) θ = residueWeight
      (tab i.castSucc) (tab i.succ) θ := by
  apply (realizes_iff basisOK basis2).mp; refine ⟨basisRows, ?_⟩
  intro i; fin_cases i <;> norm_num [basis2, Fin.sum_univ_two]

example : ∃ f : Fin 2 → Fin 2 → ℂ, (∀ k : Fin 3, (partialOperator f k.val).charpoly = ∏ i,
  (X - C (tab k i : ℂ))) ∧
    ∀ i, (∑ j, normSq (f i j)) = (![1, 1] : Fin 2 → ℝ) i := exists_realization basisOK

-- At the unchanged double root 1 the quotient (X−3)/(X−2) has a removable singularity.
-- The residue weight at 2 is one. Evaluate both from the actual canceled polynomials.
private abbrev a : Fin 3 → ℝ := ![2, 1, 1]

private abbrev b : Fin 3 → ℝ := ![3, 1, 1]

private lemma repeated (θ : ℝ) (mem : θ = 1 ∨ θ = 2) :
    residueWeight a b θ = if θ = 1 then 0 else 1 := by
  have img : univ.image a = {1, 2} := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> norm_num [a]
    · rintro (rfl | rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
  let p : ℝ[X] := (X - C 2) * (X - C 1) ^ 2
  have mon : p.Monic := (monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)
  have pa : (∏ i, (X - C (a i))) = p := by simp [a, p, Fin.prod_univ_succ, pow_two]
  have pb : (∏ i, (X - C (b i))) = (X - C 3) * (X - C 1) ^ 2 := by
    simp [b, Fin.prod_univ_succ, pow_two]
  have pd : (∏ t ∈ ({1, 2} : Finset ℝ), (X - C t)) = (X - C 1) * (X - C 2) := by norm_num
  have can : ((X - C 3) * (X - C 1) ^ 2) * ((X - C 1) * (X - C 2)) = p * ((X - C 3) * (X - C 1)) :=
    by dsimp [p]; ring
  unfold residueWeight; dsimp only; rw [img, pa, pb, pd, can, mul_divByMonic_cancel_left _ mon]
  rcases mem with rfl | rfl
  · norm_num
  · have er : ({1, 2} : Finset ℝ).erase 2 = {1} := by ext x; simp; grind
    rw [er]; norm_num

example : residueWeight a b 1 = 0 ∧ residueWeight a b 2 = 1 := by
  exact ⟨by simpa using repeated 1 (Or.inl rfl), by simpa using repeated 2 (Or.inr rfl)⟩

-- Three equal-length vectors, with interlacing spectra (0,0), (4,0), (6,2), (6,6).
private abbrev z : ℂ := (Real.sqrt 3 : ℝ)

private abbrev tight : Fin 3 → Fin 2 → ℂ := ![![2, 0], ![-1, z], ![-1, -z]]

private abbrev rows : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![4, 0], ![6, 2], ![6, 6]]

private lemma zsq : z ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma tightOp (k : Fin 4) : partialOperator tight k.val =
    (![!![0, 0; 0, 0], !![4, 0; 0, 0], !![5, -z; -z, 3], !![6, 0; 0, 6]] :
       Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) k := by
  apply Matrix.ext; intro i j; unfold partialOperator; rw [sum_filter]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, tight, vecMulVec,
    show conj z = z by simp [z], map_ofNat] <;> first
      | linear_combination zsq
      | linear_combination 2 * zsq

example : (∀ k : Fin 4, (partialOperator tight k.val).charpoly = ∏ i, (X - C (rows k i : ℂ))) ∧
    ∀ i, (∑ j, normSq (tight i j)) = 4 := by
  constructor
  · intro k; rw [tightOp]; fin_cases k <;> simp [charpoly, det_fin_two, rows, Fin.prod_univ_two,
      map_ofNat]; ring_nf; rw [← map_pow, zsq]; norm_num [map_ofNat]; ring
  · intro i; fin_cases i <;> norm_num [tight, z, Fin.sum_univ_two, normSq_ofReal, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end FrameEigenstepsTest
end
