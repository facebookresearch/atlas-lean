/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import MathlibExt.Probability.DistributionDistinguishing

namespace ProbabilityTheory

open DistinguishingProblem

private noncomputable def separated : DistinguishingProblem Bool :=
  ⟨PMF.pure false, PMF.pure true⟩

-- Check the hypothesis direction before taking an absolute difference.
example : separated.acceptance false PMF.pure = 0 := by
  simp [separated, acceptance_eq, experiment_eq]

example : separated.acceptance true PMF.pure = 1 := by
  simp [separated, acceptance_eq, experiment_eq]

-- Both signs of the acceptance difference must give advantage one.
example : separated.advantage PMF.pure = 1 := by
  simp [separated, advantage_eq, acceptance_eq, experiment_eq]

private noncomputable def flipped (b : Bool) : PMF Bool := PMF.pure (!b)

example : separated.advantage flipped = 1 := by
  simp [separated, flipped, advantage_eq, acceptance_eq, experiment_eq]

example {X : Type*} (p : PMF X) (A : X → PMF Bool) :
    (DistinguishingProblem.mk p p).advantage A = 0 := by
  simp [advantage_eq, acceptance_eq, experiment_eq]

-- The selector simp rules must still compute after either opaque transformation.
section

variable {X Y : Type*} (P : DistinguishingProblem X) (f : X → Y) (K : X → PMF Y)

example : (P.map f).law false = P.null.map f := by simp
example : (P.map f).law true = P.alternative.map f := by simp
example : (P.bind K).law false = P.null.bind K := by simp
example : (P.bind K).law true = P.alternative.bind K := by simp

end

-- The constant map erases the distinction for a test that previously achieved advantage one.
example : (separated.map (fun _ ↦ false)).advantage PMF.pure = 0 := by
  simp [separated, advantage_eq, acceptance_eq, experiment_eq]

-- The public test-composition law needs no unfolding from an importing module.
example (f : Bool → Bool) (c : Bool) (B : Bool → PMF Bool) :
    (separated.map f).experiment c B = separated.experiment c (B ∘ f) := by
  rw [experiment_map]

private noncomputable def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def noisyBit : Bool → PMF Bool
  | false => PMF.pure false
  | true => fairBit

-- After the common kernel, the flipped test accepts surely under the null and half the time
-- under the alternative.
example : (separated.bind noisyBit).acceptance false flipped = 1 := by
  rw [acceptance_eq, experiment_bind]
  simp [experiment_eq, separated, noisyBit, flipped]

example : (separated.bind noisyBit).acceptance true flipped = 1 / 2 := by
  rw [acceptance_eq, experiment_bind]
  simp [experiment_eq, separated, noisyBit, fairBit, flipped, tsum_fintype]

private def Observation : Bool → Type
  | false => Unit
  | true => Bool

private noncomputable def family : (b : Bool) → DistinguishingProblem (Observation b)
  | false => ⟨PMF.pure (), PMF.pure ()⟩
  | true => separated

example : (family false).advantage (fun (_ : Unit) ↦ PMF.pure true) = 0 := by
  change (DistinguishingProblem.mk (PMF.pure ()) (PMF.pure ())).advantage _ = 0
  simp [advantage_eq, acceptance_eq, experiment_eq]

example : (family true).advantage PMF.pure = 1 := by
  change separated.advantage PMF.pure = 1
  simp [separated, advantage_eq, acceptance_eq, experiment_eq]

end ProbabilityTheory
