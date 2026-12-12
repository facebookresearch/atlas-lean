/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OnlineExpertsCoinLowerBound
import Mathlib.Tactic

/-!
# Tests for the fair-coin regret lower bound

* For two actions and four rounds, some binary losses give every policy expected regret at least
  `1 / e`.
* A policy that always plays one of the two coin actions has expected loss exactly `T / 2`.
-/

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret

-- Two actions and four rounds: expected regret at least `√4 / (2e) = 1 / e`.
example : ∃ a b : Bool, a ≠ b ∧ ∃ ℓ : (Fin 4 → Bool) → ℕ → Bool → Set.Icc (0 : ℝ) 1,
    ∀ H : Policy Bool, 1 / Real.exp 1 ≤ ((2 : ℝ) ^ 4)⁻¹ * ∑ w : Fin 4 → Bool,
      externalRegret (fun (t : Fin 4) i => (decision H (ℓ w) t.val).weights i)
        (fun t i => (ℓ w t.val i : ℝ)) := by
  obtain ⟨a, b, hab, ℓ, -, h⟩ := exists_coinLosses_expectedRegret_ge (X := Bool) (by simp) 4
  refine ⟨a, b, hab, ℓ, fun H => ?_⟩
  have hsqrt : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := (h H).2.2
  rw [hsqrt] at h1
  calc 1 / Real.exp 1 = 2 / (2 * Real.exp 1) := by field_simp
    _ ≤ _ := h1

-- Three actions and three rounds: a policy that always plays the coin action `a` loses `3 / 2`
-- on average.
example : ∃ a b : Fin 3, a ≠ b ∧ ∃ ℓ : (Fin 3 → Bool) → ℕ → Fin 3 → Set.Icc (0 : ℝ) 1,
    ((2 : ℝ) ^ 3)⁻¹ * ∑ w : Fin 3 → Bool,
      expectedLoss
        (fun (t : Fin 3) i => (decision (ofDeterministic fun _ _ => a) (ℓ w) t.val).weights i)
        (fun t i => (ℓ w t.val i : ℝ)) = 3 / 2 := by
  obtain ⟨a, b, hab, ℓ, -, h⟩ := exists_coinLosses_expectedRegret_ge (X := Fin 3) (by simp) 3
  refine ⟨a, b, hab, ℓ, ?_⟩
  have hplay : ∀ (w : Fin 3 → Bool) (t : Fin 3),
      (decision (ofDeterministic fun _ _ => a) (ℓ w) t.val).weights a +
        (decision (ofDeterministic fun _ _ => a) (ℓ w) t.val).weights b = 1 := fun w t => by
    simp [decision, ofDeterministic, StdSimplex.weights_single, hab]
  have h1 := (h (ofDeterministic fun _ _ => a)).2.1 hplay
  rw [h1]
  norm_num

end Cslib.MachineLearning.OnlineExperts
