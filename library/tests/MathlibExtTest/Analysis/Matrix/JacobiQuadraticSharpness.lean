/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.JacobiQuadraticSharpness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.JacobiQuadraticSharpness

private abbrev Idx (d : ℕ) := Fin d ⊕ Fin d
private abbrev M (d : ℕ) := Matrix (Idx d) (Idx d) ℝ
private noncomputable abbrev κ {d : ℕ} (A : M d) := ‖A‖ * ‖A⁻¹‖
private noncomputable abbrev family (d : ℕ) : M d :=
  let U : Matrix (Fin d) (Fin d) ℝ := of fun _ _ => 1
  fromBlocks (Real.sqrt d • 1 + U) 0 0 (1 - ((d : ℝ) + Real.sqrt d)⁻¹ • U)
private noncomputable abbrev witness (d : ℕ) : Idx d → ℝ :=
  Sum.elim (fun _ : Fin d => (Real.sqrt ((d : ℝ) + Real.sqrt d))⁻¹) (fun _ : Fin d => 1)
private noncomputable abbrev jac {d : ℕ} (K : M d) := diagonal fun i => (Real.sqrt (K i i))⁻¹

-- No dimension-independent constant can replace the quadratic comparison by a linear one:
-- this constructs an SPD counterexample for every proposed natural-number factor k.
example (k : ℕ) : ∃ (d : ℕ) (K : M d) (p : Idx d → ℝ), K.PosDef ∧ (∀ i, 0 < p i) ∧
    k * κ (diagonal p * K * diagonal p) < κ (jac K * K * jac K) := by
  let d := (k + 2) ^ 2
  have hd : 2 ≤ d := (by decide : 2 ≤ 2 ^ 2).trans <| Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 2
  have ht : Real.sqrt d = (k : ℝ) + 2 := by simp [d, Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) + 2)]
  obtain ⟨hK, hJ, hD, _⟩ := jacobi_quadratic_sharpness d hd
  refine ⟨d, family d, witness d, hK, ?_, ?_⟩
  · intro i; cases i <;> dsimp [witness] <;> positivity
  · change κ (jac (family d) * family d * jac (family d)) = (d : ℝ) + Real.sqrt d - 1 at hJ
    change κ (diagonal (witness d) * family d * diagonal (witness d)) = Real.sqrt d + 1 at hD
    rw [hJ, hD, ht]; dsimp [d]; push_cast; nlinarith

-- The lower certificate is against arbitrary coordinate-dependent diagonal choices. At d=4,
-- the least condition is 3 and is attained, whereas the Jacobi condition is 5.
example : IsLeast {r : ℝ | ∃ p : Idx 4 → ℝ, (∀ i, 0 < p i) ∧
    κ (diagonal p * family 4 * diagonal p) = r} 3 ∧
    κ (jac (family 4) * family 4 * jac (family 4)) = 5 := by
  obtain ⟨_, hJ, hD, hmin⟩ := jacobi_quadratic_sharpness 4 (by decide)
  have ht : Real.sqrt (4 : ℕ) = 2 := by
    norm_cast; exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨⟨⟨witness 4, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; cases i <;> dsimp [witness] <;> positivity
  · change κ (diagonal (witness 4) * family 4 * diagonal (witness 4)) = Real.sqrt (4 : ℕ) + 1 at hD
    rw [hD, ht]; norm_num
  · rintro _ ⟨p, hp, rfl⟩; have h := hmin p hp
    change Real.sqrt (4 : ℕ) + 1 ≤ κ (diagonal p * family 4 * diagonal p) at h
    rwa [ht, show (2 : ℝ) + 1 = 3 by norm_num] at h
  · change κ (jac (family 4) * family 4 * jac (family 4)) = (4 : ℕ) + Real.sqrt (4 : ℕ) - 1 at hJ
    rw [hJ, ht]; norm_num

end MathlibExtTest.Analysis.Matrix.JacobiQuadraticSharpness
