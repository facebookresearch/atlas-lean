/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Log-modulus fibres on the punctured complex product -/

@[expose] public section

namespace MultivariateLaurent

/-- The log-modulus map from the product of `n` punctured complex planes to `ℝⁿ`. The
`i`-th coordinate of the image of `z` is the real natural logarithm of the modulus of `z i`.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 6,
Notational remarks, p. 151, https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
noncomputable def logModulus {n : ℕ} (z : Fin n → {w : ℂ // w ≠ 0}) : Fin n → ℝ :=
  fun i => Real.log ‖(z i : ℂ)‖

/-- The log-modulus fibre at `u : ℝⁿ` is the inverse image of `u` under the coordinatewise
log-modulus map on the product of `n` punctured complex planes.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Ch. 6, Notational remarks, p. 151,
https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
noncomputable def logModulusFibre {n : ℕ} (u : Fin n → ℝ) :
    Set (Fin n → {w : ℂ // w ≠ 0}) :=
  logModulus ⁻¹' {u}

/-- The log-modulus fibre at `u` is the product of centred circles of radii `exp (u i)`.
A point `z` in the punctured complex product belongs to it exactly when each modulus
`‖z i‖` equals `exp (u i)`.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Ch. 6, Notational remarks, p. 151,
https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
theorem mem_logModulusFibre_iff {n : ℕ} {u : Fin n → ℝ} {z : Fin n → {w : ℂ // w ≠ 0}} :
    z ∈ logModulusFibre u ↔ ∀ i, ‖(z i : ℂ)‖ = Real.exp (u i) := by
  change logModulus z = u ↔ _
  rw [funext_iff]
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · intro h
    simpa only [logModulus, Real.exp_log (norm_pos_iff.mpr (z i).property)] using
      congrArg Real.exp h
  · intro h
    dsimp only [logModulus]
    rw [h, Real.log_exp]

end MultivariateLaurent
