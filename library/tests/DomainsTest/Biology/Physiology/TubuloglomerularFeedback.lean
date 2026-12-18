/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.TubuloglomerularFeedback

/-!
# Tests for the compliant thick-ascending-limb feedback model

With no compliance, unit unpressurized radius, no transport and zero profiles, the fields with
zero pressure, zero flow, unit radius and zero concentration satisfy the balances, so:

* with tubule and limb of length one, they solve the wanted specification, whose assumptions
  the data satisfy, with these fields as the steady reference profiles;
* with a limb longer than the tubule, a negative transport radius and a zero Michaelis constant,
  which the wanted specification excludes, they solve the general construction.

Fields with zero radius solve neither.
-/

namespace DomainsTest.Biology.Physiology.TubuloglomerularFeedback

open Set WantedExt.Biology.TubuloglomerularFeedbackWanted
open FluidDynamics.Hydraulics.PoiseuilleSeries MathlibExt.Biology.Dynamics.MichaelisMenten

-- The constant fields satisfy the balances with no compliance and no transport.
private theorem const_balances (μ L L₀ Rₒ KM : ℝ) (hμ : 0 < μ) (hL₀ : 0 < L₀) :
    SatisfiesBalances μ 0 L L₀ Rₒ 0 KM 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) hμ hL₀
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun x _ t => ⟨one_pos, by ring, ?_, ?_, ?_⟩, fun x _ t => ⟨le_rfl, by simp [mmRate]⟩⟩
  · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [Tube.gradient] using hasDerivWithinAt_const x (Icc 0 L₀) (0 : ℝ)
  · simpa using hasDerivWithinAt_const x (Icc 0 L₀) (0 : ℝ)

-- The wanted specification with tubule and limb of length one.
private noncomputable def unitModel :=
  compliantTGFModel 1 0 1 1 1 0 1 0 0 0 0 1 1 1 (fun _ => 0) (fun _ => 1) (fun _ => 0)
    one_pos one_pos one_pos le_rfl one_pos (by simpa using contDiffOn_const) continuousOn_const
    (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    ⟨const_balances 1 1 1 1 1 one_pos _, rfl, rfl, rfl⟩

/-- The constant fields solve the wanted specification. -/
example : unitModel.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) :=
  (unitModel.2 _ _ _ _).2 ⟨const_balances 1 1 1 1 1 one_pos _, fun _ => ⟨rfl, rfl, by simp⟩⟩

/-- With a limb longer than the tubule, a negative transport radius and a zero Michaelis
constant, the constant fields solve the general construction. -/
example : compliantTGFSolution 1 0 2 1 (-1) 0 0 0 0 0 0 1 1 1 0 (fun _ => 0) (fun _ => 1)
    (fun _ => 0) one_pos one_pos (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) :=
  ⟨const_balances 1 2 1 (-1) 0 one_pos one_pos, fun _ => ⟨rfl, rfl, by simp⟩⟩

/-- Fields with zero radius are not a solution. -/
example (P Q C : ℝ → ℝ → ℝ) :
    ¬ compliantTGFSolution 1 0 1 1 1 0 1 0 0 0 0 1 1 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 0)
      one_pos one_pos P Q (fun _ _ => 0) C := fun h => by
  obtain ⟨hR, -⟩ := h.1.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ 0
  exact lt_irrefl _ hR

end DomainsTest.Biology.Physiology.TubuloglomerularFeedback
