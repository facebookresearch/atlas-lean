/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.MolecularDynamics.TimeReversal
import Mathlib.Tactic

/-!
# Checks for the time reversal of electrons with spin

The entries of the spin matrix, and the time reversal of one electron: spin up becomes the
conjugate of the spin-down component, and spin down minus the conjugate of the spin-up one.
-/

namespace DomainsTest.Chemistry.MolecularDynamics.TimeReversal

open Domains.Chemistry.MolecularDynamics

example : timeReversalSpinMatrix 0 1 = 1 := by simp [timeReversalSpinMatrix]

example : timeReversalSpinMatrix 1 0 = -1 := by simp [timeReversalSpinMatrix]

example : timeReversalSpinMatrix 0 0 = 0 ∧ timeReversalSpinMatrix 1 1 = 0 := by
  simp [timeReversalSpinMatrix]

private theorem fin_two_cases : ∀ b : Fin 2, b ≠ 1 → b = 0 := by decide

private theorem fin_two_cases' : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide

example (ψ : ElectronConfig 1 × SpinConfig 1 → ℂ) (x : ElectronConfig 1) :
    timeReversalPointwise ψ (x, fun _ => 0) = starRingEnd ℂ (ψ (x, fun _ => 1)) := by
  unfold timeReversalPointwise
  rw [Finset.sum_eq_single (fun _ => 1)]
  · simp [timeReversalSpinMatrix]
  · intro s' _ hs'
    have h1 : s' 0 ≠ 1 := fun h => hs' (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    simp [timeReversalSpinMatrix, fin_two_cases _ h1]
  · simp

example (ψ : ElectronConfig 1 × SpinConfig 1 → ℂ) (x : ElectronConfig 1) :
    timeReversalPointwise ψ (x, fun _ => 1) = -starRingEnd ℂ (ψ (x, fun _ => 0)) := by
  unfold timeReversalPointwise
  rw [Finset.sum_eq_single (fun _ => 0)]
  · simp [timeReversalSpinMatrix]
  · intro s' _ hs'
    have h0 : s' 0 ≠ 0 := fun h => hs' (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    simp [timeReversalSpinMatrix, fin_two_cases' _ h0]
  · simp

end DomainsTest.Chemistry.MolecularDynamics.TimeReversal
