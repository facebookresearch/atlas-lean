/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Soundness

/-!
# Tests: soundness of the Feynman–Kitaev construction
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev

/-! A verifier that never accepts gives ground energy at least $1 / (4 (T + 1)^3)$. -/

example {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    (hrej : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ 0) :
    1 / (4 * ((gs.length : ℝ) + 1) ^ 3) ≤
      groundEnergy (fkHamiltonian x m a gs) (fkHamiltonian_posSemidef hgs hT).isHermitian := by
  simpa using groundEnergy_fkHamiltonian_ge hgs hT hrej

/-! Acceptance at most $1/4$ gives ground energy at least $3 / (32 (T + 1)^3)$ by the rational
bound. -/

example {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    (hrej : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ 1 / 4) :
    3 / (32 * ((gs.length : ℝ) + 1) ^ 3) ≤
      groundEnergy (fkHamiltonian x m a gs) (fkHamiltonian_posSemidef hgs hT).isHermitian := by
  have h := groundEnergy_fkHamiltonian_ge_of_le hgs hT hrej
  have e : (1 - 1 / 4 : ℝ) / (8 * ((gs.length : ℝ) + 1) ^ 3) =
      3 / (32 * ((gs.length : ℝ) + 1) ^ 3) := by
    field_simp
    ring
  rwa [e] at h

/-! The legal part of a vector agrees with it at legal indices. -/

example {N T : ℕ} (φ : Fin (2 ^ (N + T)) → ℂ) (s : Fin (2 ^ (N + T)))
    (hs : IsLegalClock N T s) : legalVec (clockSlice φ) s = φ s := by
  classical
  rw [legalVec_clockSlice_apply, ite_eq_left hs]

end Cslib.Complexity.Classes.Tests
