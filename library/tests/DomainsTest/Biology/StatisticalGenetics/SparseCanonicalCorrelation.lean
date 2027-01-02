/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SparseCanonicalCorrelation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset WantedExt.Biology.SparseCanonicalCorrelationWanted

private def column : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => ![1, -1] i

private theorem standardized : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized
    column := by
  intro j
  norm_num [column, Fin.sum_univ_two]

-- The initial direction has unit length, but the only feasible tissue limit is zero.
private noncomputable def zeroTissue :=
  sparseCanonicalCorrelationFeatures 2 1 1 1 1 column column
    (hG := standardized) (hX := standardized) (hn := le_rfl) (hp₁ := by decide)
    (hp₂ := by decide) (hm := by decide) (hk := by decide) (fun _ => (1, 0))
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => Equiv.refl _)

example : zeroTissue.features = none := by
  have hs := zeroTissue.selection_spec
  cases h : zeroTissue.selected with
  | none => simp [Workflow.features, h]
  | some q =>
    rw [h] at hs
    let r := (zeroTissue.fits.original q).run 0
    have hb : (∑ i, |r.weights.2 i|) ≤ 0 := r.tissue_optimal.1.2
    have hv : r.weights.2 = 0 := by
      funext i
      fin_cases i
      simpa [Fin.sum_univ_one] using hb
    have hp : 0 < squareLength (centered (column *ᵥ r.weights.2)) := hs.1.1.2.1
    simp [hv, centered, squareLength] at hp

-- Skip an invalid first entry, break a tie by index, and retain all three features in order.
example {n p₁ p₂ k : ℕ} {G : Matrix (Fin n) (Fin p₁) ℝ} {X : Matrix (Fin n) (Fin p₂) ℝ}
    {grid : Fin 3 → ℝ × ℝ} {perms : Fin k → Equiv.Perm (Fin n)}
    (w : Workflow G X grid perms) (h₀ : ¬ w.fits.Valid 0) (h₁ : w.fits.Valid 1)
    (he : w.fits.score 1 = w.fits.score 2) :
    w.features = some (fun r => X *ᵥ ((w.fits.original 1).run r).weights.2) := by
  have hs := w.selection_spec
  cases h : w.selected with
  | none => rw [h] at hs; exact (hs 1 h₁).elim
  | some q =>
    rw [h] at hs
    fin_cases q
    · exact (h₀ hs.1).elim
    · simp [Workflow.features, h]
    · exact (show ¬ (2 : Fin 3) ≤ 1 by decide) (hs.2.2 1 h₁ he) |>.elim
