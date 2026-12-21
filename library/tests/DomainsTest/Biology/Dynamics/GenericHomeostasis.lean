/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GenericHomeostasis
import Mathlib.Tactic.FinCases

/-!
# A feed-forward chain with two homeostasis blocks

For the family `I − x`, `x² − y`, `y² − z`, the two matched edges are `x → y` and `y → z`.
Shifting the latter slope by `c` changes the equilibrium output from `I⁴` to `I⁴ + c I²`
without giving either downstream equation a direct dependence on the external input.
-/

open InputOutputNetwork Matrix MetaMathlibExt.Matrix
open scoped ContDiff

/-- A three-node feed-forward chain; every node also has self-decay.

Sources: original example for the criterion of Wang, Huang, Antoneli and Golubitsky, §1.5. -/
private def chain (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![p.1 - p.2 0, p.2 0 ^ 2 - p.2 1, p.2 1 ^ 2 - p.2 2]

/-- The allowed arrows consist precisely of self-arrows and forward nearest neighbors.

Sources: dependency pattern of the explicit chain above. -/
private abbrev edge (i j : Fin 3) : Prop := i = j ∨ i.val + 1 = j.val

private theorem adm : IsAdmissible edge 0 chain := by
  intro i p q hI h
  fin_cases i
  · simp [chain, hI rfl, h 0 (Or.inl rfl)]
  · simp [chain, h 0 (by decide), h 1 (Or.inl rfl)]
  · simp [chain, h 1 (by decide), h 2 (Or.inl rfl)]

private theorem matching (j : Fin 2) : edge j.castSucc j.succ := Or.inr rfl

example (p : Fin 3 ⊕ Fin 2 → ℝ) : IsAdmissible edge 0 (matchedPerturbation chain (.refl _) p) :=
  adm.matchedPerturbation (σ := .refl _) matching p

example (t c : ℝ) :
    let p := Sum.elim (fun _ : Fin 3 ↦ (0 : ℝ)) (![0, c] : Fin 2 → ℝ)
    matchedPerturbation chain (.refl _) p (t, ![t, t ^ 2, t ^ 4 + c * t ^ 2]) = 0 := by
  have hm : matchedWeights (n := 1) (.refl _) ![0, c] = !![0, 0, 0; 0, 0, 0; 0, c, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  dsimp only
  unfold matchedPerturbation
  simp only [Sum.elim_inr, Sum.elim_inl, hm]
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, chain]
  change ![t - t, t ^ 2 - t ^ 2, (t ^ 2) ^ 2 - (t ^ 4 + c * t ^ 2)] i +
    (∑ j : Fin 3, (!![0, 0, 0; 0, 0, 0; 0, c, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j *
      ![t, t ^ 2, t ^ 4 + c * t ^ 2] j) + 0 = 0
  rw [Fin.sum_univ_three]
  fin_cases i
  · change t - t + (0 * t + 0 * t ^ 2 + 0 * (t ^ 4 + c * t ^ 2)) + 0 = 0
    ring
  · change t ^ 2 - t ^ 2 + (0 * t + 0 * t ^ 2 + 0 * (t ^ 4 + c * t ^ 2)) + 0 = 0
    ring
  · change (t ^ 2) ^ 2 - (t ^ 4 + c * t ^ 2) +
      (0 * t + c * t ^ 2 + 0 * (t ^ 4 + c * t ^ 2)) + 0 = 0
    ring

-- Neither endpoint has a self-loop; with no regulatory vertices the loop hypothesis is empty.
example : (patternMatrix (fun i j : Fin 1 ↦ j.castSucc.val + 1 = i.succ.val)).det ≠ 0 := by
  apply core_homeostasis_det_ne_zero (n := 0) (fun i j ↦ i.val + 1 = j.val)
  · intro i hi hl
    fin_cases i <;> contradiction
  · exact .single rfl
