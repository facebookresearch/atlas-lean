/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BackgroundMortalityEquivalence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Background mortality versus post-reproductive survival in a two-strategy game

A concrete interior two-strategy instance with asymmetric survival and fertility, checking
each conclusion of the equivalence: both density equations vanish at their nullclines (which
are `14 / 19` and `26 / 19`), the stationary frequency points coincide in both directions,
the payoff-based field is `s_b` times the dynamics-based field on each strategy, and the
juvenile survival factors and nullclines satisfy the stated numeric relations.
Exact coordinate evaluations check nonzero field scaling. A second interior instance with
equal payoffs checks that both frequency fields vanish at their respective nullclines.
-/

namespace DomainsTest.Biology.Ecology.BackgroundMortalityEquivalence

open WantedExt.Biology.BackgroundMortalityEquivalenceWanted
open WantedExt.Biology.InteractionRatesReplicatorWanted (focalFertility)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- Constant asymmetric survival: strategy `0` survives with probability `1 / 2`,
strategy `1` with probability `3 / 4`. -/
private noncomputable def surv : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ => ![1 / 2, 3 / 4]

/-- Offspring numbers. -/
private def off : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

/-- An interior frequency vector. -/
private noncomputable def freq : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private theorem hs_surv : ∀ p ∈ simplex (Fin 2), ∀ i, 0 ≤ surv p i ∧ surv p i ≤ 1 := by
  intro p _ i
  fin_cases i <;> norm_num [surv]

private theorem hW_off : ∀ i j, 0 ≤ off i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [off]

private theorem hq_freq : freq ∈ simplex (Fin 2) :=
  ⟨fun i => by fin_cases i <;> norm_num [freq], by norm_num [freq, Fin.sum_univ_two]⟩

/-- Mean focal fertility of the instance. -/
private theorem hVbar : ∑ i, freq i * focalFertility surv off freq i = 19 / 9 := by
  simp only [freq, surv, off, focalFertility, Fin.sum_univ_two]
  norm_num

/-- Mean survival of the instance. -/
private theorem hsbar : ∑ i, freq i * surv freq i = 2 / 3 := by
  simp only [freq, surv, Fin.sum_univ_two]
  norm_num

private theorem hV_pos : 0 < ∑ i, freq i * focalFertility surv off freq i := by
  rw [hVbar]
  norm_num

/-- The dynamics-based nullcline of the instance. -/
private theorem hn_dyn : (1 - (1 + 1 - 2 / 3) / (19 / 9)) * 2 = (14 / 19 : ℝ) := by
  norm_num

/-- The payoff-based nullcline of the instance. -/
private theorem hn_pf : (1 - (1 - (1 / 2) * (2 / 3)) / (19 / 9)) * 2 = (26 / 19 : ℝ) := by
  norm_num

/-- The equivalence applied to the instance. -/
private theorem inst :
    let V := focalFertility surv off freq
    let Vbar := ∑ i, freq i * V i
    let sbar := ∑ i, freq i * surv freq i
    let A_dyn := fun (n : ℝ) =>
      Matrix.replicateCol (Fin 2) (fun i => V i * (1 - n / 2) + surv freq i)
    let A_pf := fun (n : ℝ) =>
      Matrix.replicateCol (Fin 2) (fun i => V i * (1 - n / 2) + (1 / 2) * surv freq i)
    let G_dyn := fun (n : ℝ) => n * (Vbar * (1 - n / 2) + sbar - 1 - 1)
    let G_pf := fun (n : ℝ) => n * (Vbar * (1 - n / 2) + (1 / 2) * sbar - 1)
    let n_dyn := (1 - (1 + 1 - sbar) / Vbar) * 2
    let n_pf := (1 - (1 - (1 / 2) * sbar) / Vbar) * 2
    (G_dyn n_dyn = 0 ∧ G_pf n_pf = 0) ∧
    ((∀ i, replicatorField (A_dyn n_dyn) freq i = 0) ↔
      (∀ i, replicatorField (A_pf n_pf) freq i = 0)) ∧
    (∀ i, replicatorField (A_pf n_pf) freq i =
      (1 / 2) * replicatorField (A_dyn n_dyn) freq i) ∧
    (1 - n_dyn / 2 = (1 - n_pf / 2) / (1 / 2)) ∧
    n_dyn = (1 - (1 - (1 / 2) * sbar) / ((1 / 2) * Vbar)) * 2 :=
  background_mortality_post_reproductive_survival_equivalence
    (ι := Fin 2) surv off hs_surv hW_off 2 1 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) freq hq_freq hV_pos

/-- Both density equations vanish at their nullclines. -/
example : (14 / 19 : ℝ) * ((19 / 9 : ℝ) * (1 - (14 / 19) / 2) + 2 / 3 - 1 - 1) = 0 ∧
    (26 / 19 : ℝ) * ((19 / 9 : ℝ) * (1 - (26 / 19) / 2) + (1 / 2) * (2 / 3) - 1) = 0 := by
  rw [← hn_dyn, ← hn_pf, ← hVbar, ← hsbar]
  exact inst.1

/-- The stationary frequency points coincide, in both directions. -/
example : (∀ i, replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (14 / 19 : ℝ) / 2) + surv freq j)) freq i = 0) ↔
    (∀ i, replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (26 / 19 : ℝ) / 2)
      + (1 / 2) * surv freq j)) freq i = 0) := by
  rw [← hn_dyn, ← hn_pf, ← hVbar, ← hsbar]
  exact inst.2.1

/-- The payoff-based field is `s_b` times the dynamics-based field on each strategy. -/
example (i : Fin 2) : replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (26 / 19 : ℝ) / 2)
      + (1 / 2) * surv freq j)) freq i
    = (1 / 2) * replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (14 / 19 : ℝ) / 2) + surv freq j)) freq i := by
  rw [← hn_dyn, ← hn_pf, ← hVbar, ← hsbar]
  exact inst.2.2.1 i

/-- The juvenile survival factors satisfy `J_dyn = J_pf / s_b`. -/
example : (1 : ℝ) - (14 / 19) / 2 = (1 - (26 / 19) / 2) / (1 / 2) := by
  rw [← hn_dyn, ← hn_pf, ← hVbar, ← hsbar]
  exact inst.2.2.2.1

/-- The dynamics-based nullcline in terms of `s_b`. -/
example : (1 - (1 + 1 - 2 / 3) / (19 / 9)) * 2
    = (1 - (1 - (1 / 2) * (2 / 3)) / ((1 / 2) * (19 / 9))) * (2 : ℝ) := by
  rw [← hVbar, ← hsbar]
  exact inst.2.2.2.2

/-- The dynamics-based field has nonzero coordinates at its nullcline. -/
example (i : Fin 2) : replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (14 / 19 : ℝ) / 2) + surv freq j)) freq i
    = ![-37 / 114, 37 / 114] i := by
  fin_cases i <;>
    norm_num [replicatorField, Matrix.mulVec, dotProduct, Matrix.replicateCol,
      focalFertility, freq, surv, off, Fin.sum_univ_two]

/-- The payoff-based field has half the nonzero dynamics-based coordinates. -/
example (i : Fin 2) : replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
    focalFertility surv off freq j * (1 - (26 / 19 : ℝ) / 2)
      + (1 / 2) * surv freq j)) freq i = ![-37 / 228, 37 / 228] i := by
  fin_cases i <;>
    norm_num [replicatorField, Matrix.mulVec, dotProduct, Matrix.replicateCol,
      focalFertility, freq, surv, off, Fin.sum_univ_two]

private noncomputable def stationarySurv : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => 1 / 2

private def stationaryOff : Matrix (Fin 2) (Fin 2) ℝ := !![4, 6; 6, 5]

/-- Both fields vanish at an interior stationary point with positive density nullclines. -/
example :
    (∀ i, replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
      focalFertility stationarySurv stationaryOff freq j * (1 - (7 / 8 : ℝ) / 2)
        + stationarySurv freq j)) freq i = 0) ∧
    (∀ i, replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
      focalFertility stationarySurv stationaryOff freq j * (1 - (23 / 16 : ℝ) / 2)
        + (1 / 2) * stationarySurv freq j)) freq i = 0) := by
  have hsurv : ∀ p ∈ simplex (Fin 2), ∀ i,
      0 ≤ stationarySurv p i ∧ stationarySurv p i ≤ 1 := by
    intro p _ i
    norm_num [stationarySurv]
  have hoff : ∀ i j, 0 ≤ stationaryOff i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [stationaryOff]
  have hmeanFertility : ∑ i, freq i * focalFertility stationarySurv stationaryOff freq i
      = 8 / 3 := by
    norm_num [focalFertility, freq, stationarySurv, stationaryOff, Fin.sum_univ_two]
  have hmeanSurvival : ∑ i, freq i * stationarySurv freq i = 1 / 2 := by
    norm_num [freq, stationarySurv, Fin.sum_univ_two]
  have h := background_mortality_post_reproductive_survival_equivalence
    (ι := Fin 2) stationarySurv stationaryOff hsurv hoff 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) freq hq_freq (by
      rw [hmeanFertility]
      norm_num)
  have hiff := h.2.1
  norm_num only [hmeanFertility, hmeanSurvival] at hiff
  have hdyn : ∀ i, replicatorField (Matrix.replicateCol (Fin 2) (fun j =>
      focalFertility stationarySurv stationaryOff freq j * (1 - (7 / 8 : ℝ) / 2)
        + stationarySurv freq j)) freq i = 0 := by
    intro i
    fin_cases i <;>
      norm_num [replicatorField, Matrix.mulVec, dotProduct, Matrix.replicateCol,
        focalFertility, freq, stationarySurv, stationaryOff, Fin.sum_univ_two]
  refine ⟨hdyn, ?_⟩
  have hpf := hiff.mp (by simpa only [show (1 - (7 / 8 : ℝ) / 2) = 9 / 16 by norm_num]
    using hdyn)
  simpa only [show (1 - (23 / 16 : ℝ) / 2) = 9 / 32 by norm_num] using hpf

end DomainsTest.Biology.Ecology.BackgroundMortalityEquivalence
