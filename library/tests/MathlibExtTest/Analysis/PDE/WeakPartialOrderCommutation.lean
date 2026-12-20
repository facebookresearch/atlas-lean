/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WeakPartialOrderCommutation

/-!
# Tests for the order and commutation of weak partials
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn MemSobolevOn)
open WantedExt.Analysis.WeakPartialOrderCommutationWanted (weak_partial_order_commute)

-- At the endpoint p = ∞, the two coordinate orders in the plane agree almost everywhere.
example {Ω : Set (E 2)} (hΩ : IsOpen Ω) {u : E 2 → ℝ} (hu : MemSobolevOn 2 ⊤ Ω u) :
    ∃ v₀ v₁ w₀₁ w₁₀ : E 2 → ℝ,
      IsWeakDerivOn Ω (Pi.single 0 1) u v₀ ∧ MemSobolevOn 1 ⊤ Ω v₀ ∧
      IsWeakDerivOn Ω (Pi.single 1 1) u v₁ ∧ IsWeakDerivOn Ω (Pi.single 1 1) v₀ w₀₁ ∧
      IsWeakDerivOn Ω (Pi.single 0 1) v₁ w₁₀ ∧ w₀₁ =ᵐ[volume.restrict Ω] w₁₀ := by
  let e (i : Fin 2) : Fin 2 → ℕ := Pi.single i 1
  have he (i : Fin 2) : ∑ j, e i j = 1 := by simp [e]
  obtain ⟨v₀, hv₀, hv₀p, h⟩ := weak_partial_order_commute hΩ (by decide) le_top hu (e 0)
    (by simp [he]) (by simp [he])
  obtain ⟨v₁, _, w₀₁, w₁₀, hv₁, _, h₀₁, h₁₀, heq, heq'⟩ := h (e 1) (by simp [he])
  exact ⟨v₀, v₁, w₀₁, w₁₀, hv₀, by simpa [he] using hv₀p, hv₁, h₀₁, h₁₀, heq.trans heq'.symm⟩

-- At full order only β = 0 is allowed; the derivative is still in L¹.
example {Ω : Set (E 1)} (hΩ : IsOpen Ω) {u : E 1 → ℝ} (hu : MemSobolevOn 2 1 Ω u) :
    ∃ v w : E 1 → ℝ, IsWeakDerivOn Ω (fun _ => 2) u v ∧ MemLp v 1 (volume.restrict Ω) ∧
      IsWeakDerivOn Ω 0 v w := by
  let α : Fin 1 → ℕ := fun _ => 2
  obtain ⟨v, hv, hvp, h⟩ := weak_partial_order_commute hΩ (by decide) le_rfl hu α
    (by simp [α]) (by simp [α])
  obtain ⟨_, _, w, _, _, _, hw, _⟩ := h 0 (by simp [α])
  exact ⟨v, w, hv, hvp.1, hw⟩
