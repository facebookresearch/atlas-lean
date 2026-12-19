/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CoupledContagionSociality.Replicator

/-!
# Tests for sociality under a beneficial and a costly contagion

* `R_opt` and `R_ESS` for `α = 1/2` on each side of `c = 1`: for `c = 1/2`, `R_opt = 2 < 3 = R_ESS`;
  for `c = 1`, both are `2`; for `c = 2`, `R_ESS = 3/2 < 2 = R_opt`. For `α = 1/4` and `c = 4`, the
  singular strategy `1/4 + 1/3` is below `1` and `R_ESS = 1`.
* The monomorphic prevalence `(1 - 1/R)_+` at `R = 2` and `R = 1/2`, and the endemic prevalence
  of a single group with `R = 2`, which is the same `1/2`.
* The net reproduction number of two strategies at `f = 1/2` with `R_m = 3`, `R_r = 1`.
* The selection gradient for `α = 1/2`, `c = 1/2` is `1/8` at `R_r = 2` and `0` at the singular
  strategy `R_r = 3`.
* The proposition applies to the source's example `R_m = 3`, `R_r = 7`, `α = c = 1/4`.
-/

@[expose] public section

open Real Set

namespace DomainsTest.Biology.Epidemiology.CoupledContagionSociality

open Domains.Biology.Epidemiology.CoupledContagionSociality
open Domains.Biology.Epidemiology.ProportionateMixingSIS

/-! ### Socially optimal and evolutionarily stable sociality -/

example : optimalSociality (1 / 2) (1 / 2) = 2 := by
  norm_num [optimalSociality]

example : essSociality (1 / 2) (1 / 2) = 3 := by
  norm_num [essSociality]

example : optimalSociality (1 / 2) (1 / 2) < essSociality (1 / 2) (1 / 2) :=
  optimalSociality_lt_essSociality (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : optimalSociality (1 / 2) 1 = 2 ∧ essSociality (1 / 2) 1 = 2 := by
  norm_num [optimalSociality, essSociality]

example : optimalSociality (1 / 2) 2 = 2 ∧ essSociality (1 / 2) 2 = 3 / 2 := by
  norm_num [optimalSociality, essSociality]

example : essSociality (1 / 2) 2 < optimalSociality (1 / 2) 2 :=
  essSociality_lt_optimalSociality (by norm_num) (by norm_num) (by norm_num)

/-- When the bad contagion spreads much more readily, selection drives sociality down to
`R_ESS = 1`, where the good contagion cannot spread. -/
example : essSociality (1 / 4) 4 = 1 := by
  norm_num [essSociality]

/-! ### Prevalences -/

example : monomorphicPrevalence 2 = 1 / 2 := by
  rw [monomorphicPrevalence_of_one_le (by norm_num)]
  norm_num

example : monomorphicPrevalence (1 / 2) = 0 :=
  monomorphicPrevalence_of_le_one (by norm_num) (by norm_num)

/-- A single group with reproduction number `2` has endemic prevalence `1/2 = 1 - 1/2`. -/
example : endemicPrevalence (fun _ : Unit => (1 : ℝ)) (fun _ => 2) () = 1 / 2 := by
  have hq : ∀ i : Unit, (0 : ℝ) < (fun _ => 1) i := fun _ => one_pos
  have hR : ∀ i : Unit, (0 : ℝ) < (fun _ => 2) i := fun _ => two_pos
  have hratio : ratioSum (fun _ : Unit => (1 : ℝ)) (fun _ => 2) (1 / 2) = 1 := by
    norm_num [ratioSum, contactWeight]
  have hE := eq_endemicForce hq hR (by norm_num) hratio
  rw [endemicPrevalence, ← hE]
  norm_num

example : netReproductionNumber (strategyFractions (1 / 2)) (strategyR 3 1) = 5 / 2 := by
  rw [netReproductionNumber_strategy]
  norm_num

/-! ### The selection gradient -/

example : selectionGradient (1 / 2) (1 / 2) 2 = 1 / 8 := by
  rw [selectionGradient_eq (by norm_num) (by norm_num)]
  norm_num

example : selectionGradient (1 / 2) (1 / 2) 3 = 0 := by
  rw [selectionGradient_eq (by norm_num) (by norm_num)]
  norm_num

/-! ### The proposition on the source's example -/

/-- The source's Fig. 3 example, `R_r = 7`, `R_m = 3` and `α = c = 1/4`, meets the hypotheses of
the proposition. -/
example := pairwise_competition (α := 1 / 4) (c := 1 / 4) (Rm := 3) (Rr := 7) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

end DomainsTest.Biology.Epidemiology.CoupledContagionSociality
