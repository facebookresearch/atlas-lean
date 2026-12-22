/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.DominanceInteraction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Hard and fractional dosages in a multiallelic logistic model -/

open WantedExt.Biology.DominanceInteractionWanted

private noncomputable def hardCall : Dosage 3 :=
  ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩]

-- A heterozygote carrying the reference allele has no additive contribution from it,
-- but both alleles contribute their dominance effects: 5 + 2 + 11 = 18.
example :
    let M := (dominanceAndInteractionModels 3 (by decide)).val
    let p := M.interaction 1 ![5, 7]
      (fun q => (![2, 3, 11] : Fin 3 → ℝ) q.val.1 + (![2, 3, 11] : Fin 3 → ℝ) q.val.2)
      (-1) hardCall
    Real.log ((p : ℝ) / (1 - p)) = 18 := by
  let d : Fin 3 → ℝ := ![2, 3, 11]
  let spec := (dominanceAndInteractionModels 3 (by decide)).property
  have hc (j : Fin 3) : (hardCall j : ℝ) = 0 ∨ (hardCall j : ℝ) = 1 ∨ (hardCall j : ℝ) = 2 := by
    fin_cases j <;> norm_num [hardCall]
  have hs : (∑ j, (hardCall j : ℝ)) = 2 := by norm_num [Fin.sum_univ_succ, hardCall]
  dsimp only
  rw [spec.2.2.2.2.1 1 ![5, 7] d (-1) hardCall hc hs, spec.2.1]
  norm_num [Fin.sum_univ_succ, d, hardCall, heterozygosity, Fin.castLE]

private noncomputable def fractional : Dosage 2 :=
  ![⟨1 / 2, by norm_num⟩, ⟨3 / 2, by norm_num⟩]

private def onlyPair : AllelePair 2 := ⟨(0, 1), by decide⟩

private theorem sum_two_alleles (f : AllelePair 2 → ℝ) : (∑ p, f p) = f onlyPair := by
  have h : ∀ p : AllelePair 2, p = onlyPair := by decide
  apply Finset.sum_eq_single onlyPair
  · intro p _ hne
    exact (hne (h p)).elim
  · simp

-- These fractional dosages still sum to two, but with d = (1, 2) the two log odds differ.
example :
    let M := (dominanceAndInteractionModels 2 (by decide)).val
    let d : Fin 2 → ℝ := ![1, 2]
    let p := M.dominance 0 (fun _ => 0) d 0 fractional
    let q := M.interaction 0 (fun _ => 0) (fun r => d r.val.1 + d r.val.2) 0 fractional
    (∑ i, (fractional i : ℝ)) = 2 ∧
      Real.log ((p : ℝ) / (1 - p)) = 3 / 2 ∧ Real.log ((q : ℝ) / (1 - q)) = 9 / 4 := by
  let spec := (dominanceAndInteractionModels 2 (by decide)).property
  dsimp only
  rw [spec.2.1, spec.2.2.1, sum_two_alleles]
  norm_num [fractional, Fin.sum_univ_succ, heterozygosity, onlyPair]

-- Nominal interaction-minus-dominance coefficient counts can be negative, zero, or positive.
example : (Fintype.card (AllelePair 2) : ℤ) - 2 = -1 ∧
    (Fintype.card (AllelePair 3) : ℤ) - 3 = 0 ∧ (Fintype.card (AllelePair 4) : ℤ) - 4 = 2 := by
  decide

-- A likelihood gain of three is evaluated at deviance six, not minus six.
example : (dominanceAndInteractionModels 4 (by decide)).val.calibration 2 (by decide) (-5) (-2) =
    ProbabilityTheory.chiSquareSurvival 2 6 := by
  rw [(dominanceAndInteractionModels 4 (by decide)).property.2.2.2.2.2.2.2.2.2.2]
  norm_num
