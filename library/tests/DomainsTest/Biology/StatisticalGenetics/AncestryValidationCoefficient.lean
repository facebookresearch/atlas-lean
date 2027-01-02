/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AncestryValidationCoefficient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the ancestry validation coefficient

* Noise-free expression of one gene with difference `2`, in a sample of population 1, one of
  population 2 and an admixed sample with ancestry `1/2`, satisfies the validation model with
  `c = 1/2`, and the cis–trans model with local ancestry `1`, `c_cis = 1/20` and `c_trans = 19/50`.
* Admixed slopes `(1/2, 1)` that are `1/2` times the population differences `(1, 2)` give the
  regression form `1/2` without correction, and `5/8` with the correction `1`.
* `c_cis = 1/20` and `c_trans = 19/50` give `π_cis = 5/43`.
* `Q_ST` is `0`, `1/3` and `1` at `F = 0`, `1/2` and `1`.
-/

open Domains.Biology.StatisticalGenetics.AncestryValidation

/-- Noise-free expression `2`, `0` and `1/2` with `a = 2` and `c = 1/2`, in samples of population 1,
population 2 and an admixed sample with ancestry `1/2`, satisfies the validation model. -/
example : IsValidationModel (G := Unit) (fun _ => ![2, 0, 1 / 2]) (fun _ _ => 0) ![1, 0, 1 / 2]
    {2} (fun _ => 2) (1 / 2) (fun s => by fin_cases s <;> norm_num)
    (fun s hs => by fin_cases s <;> simp_all) (fun s hs => by
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      norm_num) := by
  refine ⟨fun g s hs => ?_, fun g s hs => ?_⟩
  · fin_cases s <;> simp_all
  · simp only [Set.mem_singleton_iff] at hs
    subst hs
    norm_num

/-- The admixed sample with local ancestry `1`, `c_cis = 1/20` and `c_trans = 19/50` has
expression `12/25` in the cis–trans model. -/
example : IsCisTransModel (G := Unit) (fun _ => ![2, 0, 12 / 25]) (fun _ _ => 0)
    (fun _ _ => 1) ![1, 0, 1 / 2] {2} (fun _ => 2) (1 / 20) (19 / 50)
    (fun s => by fin_cases s <;> norm_num) (fun s hs => by fin_cases s <;> simp_all)
    (fun s hs => by
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      norm_num) := by
  intro g s hs
  simp only [Set.mem_singleton_iff] at hs
  subst hs
  norm_num

/-- Admixed slopes that are `1/2` times the population differences give `1/2` without
correction. -/
example : validationCoefficient (G := Fin 2) ![1 / 2, 1] ![1, 2] 0
    (by norm_num [Fin.sum_univ_two]) = 1 / 2 := by
  norm_num [validationCoefficient, Fin.sum_univ_two]

/-- The correction `1` raises the regression form to `5/8`. -/
example : validationCoefficient (G := Fin 2) ![1 / 2, 1] ![1, 2] 1
    (by norm_num [Fin.sum_univ_two]) = 5 / 8 := by
  norm_num [validationCoefficient, Fin.sum_univ_two]

/-- `c_cis = 1/20` and `c_trans = 19/50` give `π_cis = 5/43`. -/
example : cisProportion (1 / 20) (19 / 50) (by norm_num) = 5 / 43 := by
  norm_num [cisProportion]

/-- `Q_ST` is `0`, `1/3` and `1` at `F = 0`, `1/2` and `1`. -/
example : qst 0 (by norm_num) = 0 ∧ qst (1 / 2) (by norm_num) = 1 / 3 ∧
    qst 1 (by norm_num) = 1 := by
  norm_num [qst]
