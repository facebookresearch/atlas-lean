/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.MisspecifiedExposureMappings
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A misspecified exposure mapping with an unbiased Horvitz–Thompson estimator

Two units receive independent fair-coin treatments (each of the four assignments has mass
`1/4`), and each unit's exposure is its own treatment, `D i z = z i`. Each unit's outcome is
`1[z i] + 10 * 1[z j]` for the other unit `j`, so it depends on the other unit's treatment and the
exposure mapping is misspecified. The exposure probabilities of both exposures are `1/2`, the
expected exposure effect `τ(true, false)` is `1`, and the unbiasedness theorem
`designExpectation_horvitzThompsonExposureEffect` of
`Domains.Biology.Epidemiology.MisspecifiedExposureMappings` gives the expectation `1` of the
Horvitz–Thompson estimator. With the correctly specified outcome `3 * 1[z i]` instead,
`expectedExposureEffect_eq_of_correctlySpecified` gives `τ(true, false) = 3`.

Source: F. Sävje, "Causal inference with misspecified exposure mappings: separating definitions
and assumptions", Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Definition 1,
Section 5.1 and Lemma S4 of the supplement (arXiv:2103.06471v2).
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MisspecifiedExposureMappings

open WantedExt.Biology.AverageCausalEffectsWanted
open Domains.Biology.Epidemiology.MisspecifiedExposureMappings

/-- A sum over the four treatment assignments of two units. -/
private theorem sum_assignments_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ z, f z = f (Fin.cons true (Fin.cons true finZeroElim)) +
      f (Fin.cons true (Fin.cons false finZeroElim)) +
      f (Fin.cons false (Fin.cons true finZeroElim)) +
      f (Fin.cons false (Fin.cons false finZeroElim)) := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type]
  ring

/-- Unit `i`'s outcome `1[z i] + 10 * 1[z j]`, where `j` is the other unit. -/
private noncomputable def outcome : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun i z => (if z i then 1 else 0) + (if z (1 - i) then 10 else 0)

/-- Both units receive each exposure with probability `1/2`. -/
private theorem exposureProbability_eq (i : Fin 2) (d : Bool) :
    exposureProbability (fun _ => (1 / 4 : ℝ)) (fun i z => z i) i d = 1 / 2 := by
  unfold exposureProbability designExpectation
  rw [sum_assignments_two]
  fin_cases i <;> cases d <;> norm_num [Fin.cons_zero, Fin.cons_one]

/-- The expected exposure effect of being treated is `1`: the other unit's treatment, which the
exposure mapping ignores, averages out. -/
private theorem expectedExposureEffect_eq_one :
    expectedExposureEffect (fun _ => (1 / 4 : ℝ)) outcome (fun i z => z i) true false = 1 := by
  unfold expectedExposureEffect expectedPotentialOutcome exposureProbability designExpectation
    outcome
  simp only [Fin.sum_univ_two, sum_assignments_two]
  norm_num [Fin.cons_zero, Fin.cons_one]

/-- The Horvitz–Thompson estimator has expectation `1`, the expected exposure effect, although
the exposure mapping is misspecified. -/
example :
    designExpectation (fun _ => (1 / 4 : ℝ))
      (horvitzThompsonExposureEffect (fun _ => (1 / 4 : ℝ)) outcome (fun i z => z i) true false) =
      1 := by
  rw [designExpectation_horvitzThompsonExposureEffect _ _ _ _ _
      (fun i => by rw [exposureProbability_eq]; norm_num)
      (fun i => by rw [exposureProbability_eq]; norm_num),
    expectedExposureEffect_eq_one]

/-- With the correctly specified outcome `3 * 1[z i]`, the expected exposure effect of being
treated is the Aronow–Samii effect `3`. -/
example :
    expectedExposureEffect (n := 2) (fun _ => (1 / 4 : ℝ))
      (fun i z => if z i then (3 : ℝ) else 0) (fun i z => z i) true false = 3 := by
  rw [expectedExposureEffect_eq_of_correctlySpecified (fun _ => (1 / 4 : ℝ))
      (fun i z => if z i then (3 : ℝ) else 0) (fun i z => z i)
      (fun _ d => if d then (3 : ℝ) else 0) (fun _ _ => rfl) true false
      (fun i => by rw [exposureProbability_eq]; norm_num)
      (fun i => by rw [exposureProbability_eq]; norm_num)]
  norm_num [Fin.sum_univ_two]

end DomainsTest.Biology.Epidemiology.MisspecifiedExposureMappings
