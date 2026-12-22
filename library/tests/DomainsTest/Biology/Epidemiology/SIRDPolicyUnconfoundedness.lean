/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRDPolicyUnconfoundedness
import Mathlib.Tactic.NormNum

/-!
# Unconfoundedness and ATT identification under stochastic SIRD dynamics: tests

The state history of the stochastic SIRD model, and the full name and universe of the theorem.
-/

namespace DomainsTest.Biology.Epidemiology.SIRDPolicyUnconfoundedness

open WantedExt.Biology.SIRDPolicyUnconfoundednessWanted

-- The history of period `0` is empty.
example {Ω : Type*} (F : ℕ → Ω → Fin 4 → ℝ) (ω : Ω) :
    stateHistory F 0 ω = fun j => j.elim0 :=
  funext fun j => j.elim0

-- Entry `j` of the history is the state of period `j + 1`.
example {Ω : Type*} (F : ℕ → Ω → Fin 4 → ℝ) (k : ℕ) (j : Fin k) (ω : Ω) :
    stateHistory F k ω j = F (j.val + 1) ω :=
  rfl

-- The history of three periods lists the states of periods `1, 2, 3`.
example : stateHistory (fun (t : ℕ) (_ : Unit) (j : Fin 4) => (t : ℝ) + j) 3 () ⟨1, by norm_num⟩ 2 =
    4 := by
  simp [stateHistory]
  norm_num

-- The theorem is stated at any universe of the sample space.
example := @sird_policy_unconfoundedness_and_att.{0}

end DomainsTest.Biology.Epidemiology.SIRDPolicyUnconfoundedness
