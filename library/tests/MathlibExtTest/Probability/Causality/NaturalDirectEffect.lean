/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Causality.NaturalDirectEffect
import Mathlib.Tactic.NormNum

/-! # Natural direct effects with unit-specific and treatment-specific mediators -/

namespace MathlibExtTest.Probability.Causality.NaturalDirectEffect

open MathlibExt.Probability.Causality
open MeasureTheory
open WantedExt.Probability.Statistics.MediationFormulaWanted (nestedMean)

private def mediator (x u : Bool) : ℝ :=
  if x then 0 else if u then 3 else 1

private def joint (x : Bool) (z : ℝ) (u : Bool) : ℝ :=
  (if x then -z else z) + if u then 1 else 0

private def response (x u : Bool) : ℝ :=
  joint x (mediator x u) u

-- Holding the mediator at its reference value gives a different size for each unit.
example : naturalDirectEffect mediator response joint false false true = -2 ∧
    naturalDirectEffect mediator response joint true false true = -6 := by
  norm_num [naturalDirectEffect, joint, response, mediator]

example : nestedMean (Measure.dirac true) mediator joint true false - response false true = -6 := by
  rw [← naturalDirectEffect_eq_nestedMean_dirac_sub]
  norm_num [naturalDirectEffect, joint, response, mediator]

example : HasNaturalDirectEffect mediator response joint true := by
  rw [hasNaturalDirectEffect_iff_nestedMean_dirac]
  refine ⟨false, true, ?_⟩
  norm_num [nestedMean, joint, response, mediator]

-- The residual uses the same nested response as the signed direct effect.
example : response true true - response false true =
    naturalDirectEffect mediator response joint true false true +
      (response true true - joint true (mediator false true) true) := by
  rw [add_comm, naturalDirectEffect, sub_add_sub_cancel]

-- A singleton treatment space can witness the predicate without composition.
example : HasNaturalDirectEffect (fun _ _ : Unit => ()) (fun _ _ => 0)
    (fun _ _ _ => 1) () :=
  ⟨(), (), one_ne_zero⟩

-- Under composition, a response depending only on the mediator has no direct effect.
example : ¬ HasNaturalDirectEffect mediator mediator (fun _ z _ => z) false := by
  exact (not_hasNaturalDirectEffect_iff_of_composition mediator mediator (fun _ z _ => z)
    false (fun _ => rfl)).2 (fun _ _ _ => rfl)

end MathlibExtTest.Probability.Causality.NaturalDirectEffect
