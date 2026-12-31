/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.UniformlyChargedBallEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the self-energy of a uniformly charged ball

For unit charge, unit permittivity, and unit radius, these tests evaluate the total electrostatic
energy, the interior and exterior field energies, the growing-shell charge and energy derivatives
at radius `1/2`, the interval integral of the shell cost, the constant-density expression, and the
divergence as the radius approaches zero from above.

Source: [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II
(§8-1, (8.4)–(8.7); §8-5, (8.27)–(8.28), (8.30), (8.35);
§28-1, (28.1)–(28.2))][feynman2010II].
-/

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace MathlibExtTest.Physics.UniformlyChargedBallEnergy

local notation "V" => EuclideanSpace ℝ (Fin 3)

example :
    let density (a R : ℝ) (x : V) := if ‖x‖ ≤ R then 3 * a / (4 * π * R ^ 3) else 0
    let φ (a R : ℝ) (x : V) := 1 / (4 * π * 1) * ∫ y, density a R y / ‖x - y‖
    let U (a R : ℝ) := (1 / 2 : ℝ) * ∫ x, density a R x * φ a R x
    let E := fun x : V ↦ -gradient (φ 1 1) x
    let c := 3 * (1 : ℝ) / (4 * π * 1 ^ 3)
    let cost := fun r : ℝ ↦ r ^ 3 * (4 * π * c * r ^ 2) / (4 * π * 1 * r)
    U 1 1 = 3 / (20 * π) ∧
    (1 / 2 : ℝ) * (∫ x, ‖E x‖ ^ 2) = 3 / (20 * π) ∧
    (1 / 2 : ℝ) * (∫ x in ball (0 : V) 1, ‖E x‖ ^ 2) = 1 / (40 * π) ∧
    (1 / 2 : ℝ) * (∫ x in (closedBall (0 : V) 1)ᶜ, ‖E x‖ ^ 2) = 1 / (8 * π) ∧
    HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 / 4) (1 / 2) ∧
    HasDerivAt (fun s : ℝ ↦ U (s ^ 3) s) (3 / (64 * π)) (1 / 2) ∧
    (∫ r in (0 : ℝ)..1, cost r) = U 1 1 ∧
    U 1 1 = 4 * π * c ^ 2 * 1 ^ 5 / (15 * 1) ∧
    Tendsto (U 1) (𝓝[>] 0) atTop := by
  have h := MathlibExt.Physics.uniformlyChargedBall_energy (Q := 1) (ε₀ := 1) zero_lt_one
  have h1 := h.1 1 zero_lt_one
  dsimp only at h h1 ⊢
  have hU : (1 / 2 : ℝ) * ∫ x : V, (if ‖x‖ ≤ 1 then 3 * 1 / (4 * π * 1 ^ 3) else 0) *
      (1 / (4 * π * 1) *
        ∫ y : V, (if ‖y‖ ≤ 1 then 3 * 1 / (4 * π * 1 ^ 3) else 0) / ‖x - y‖) =
      3 / (20 * π) := by
    rw [h1.2.1]; field_simp; ring
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, h1.2.2.2.2.2.2, h.2 one_ne_zero⟩
  · rw [← h1.1, hU]
  · rw [h1.2.2.1]; field_simp
  · rw [h1.2.2.2.1]; field_simp
  · have hd := (h1.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).1
    convert hd using 1
    · funext r; ring
    · field_simp; ring
  · have hd := (h1.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2
    convert hd using 1
    · funext s; simp only [one_mul, one_pow, div_one]
    · field_simp; ring
  · convert h1.2.2.2.2.2.1 using 1
    congr 1; funext r; simp only [one_mul, one_pow, div_one]

#print axioms MathlibExt.Physics.uniformlyChargedBall_energy

end MathlibExtTest.Physics.UniformlyChargedBallEnergy
