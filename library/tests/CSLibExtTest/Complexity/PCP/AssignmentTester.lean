/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.AssignmentTester

open Cslib.Complexity.Classes Cslib.Complexity.PCP
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

variable {q : ℕ} {ε : ℝ} {P : ℕ × List (ℕ × List ℕ) → CSPInstance}

-- For the identity circuit, the satisfying extension must retain the input bit.
example (h : IsAssignmentTester q ε P) :
    let G := P (1, [(0, [0])])
    ∃ hn : 1 ≤ G.1, ∃ σ : Fin G.1 → Fin G.2.1,
      (σ (Fin.castLE hn (0 : Fin 1))).val = 1 ∧ cspVal G σ = 1 := by
  obtain ⟨hn, hG⟩ := (h.2.2.2 1 [.var 0] (by simp) (by
    simp [WellFormedCircuit, gateInputs])).2.2
  obtain ⟨σ, hσ, hval⟩ := (hG (fun _ => true)).1 rfl
  exact ⟨hn, σ, hσ 0, hval⟩

-- With no inputs and constant false output the distance is one, not zero.
example (h : IsAssignmentTester q ε P) :
    let G := P (0, [(1, [0])])
    ∀ σ, ε ≤ 1 - (cspVal G σ : ℝ) := by
  obtain ⟨_, hG⟩ := (h.2.2.2 0 [.const false] (by simp) (by
    simp [WellFormedCircuit, gateInputs])).2.2
  intro G σ
  have bound := (hG (fun _ => false)).2 (by simp [circuitEval, gateValue]) σ
    (fun i => Fin.elim0 i)
  simp [Set.Nonempty, circuitEval, gateValue] at bound
  exact bound
