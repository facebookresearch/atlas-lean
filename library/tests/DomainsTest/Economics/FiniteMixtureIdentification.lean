/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.FiniteMixtureIdentification
import Mathlib.Algebra.BigOperators.Option

/-!
# Tests for the identification of finite mixtures of dynamic discrete choices

* With one type, `L` is the `1 × 1` matrix `1` for the empty family of states, so the first
  identification result applies to every baseline model with one type and positive
  first-period probability of choosing `1` at some state: any baseline model with the same
  adjusted law of its first three periods has the same type probability and the same
  probabilities of choosing `1` at every state.
-/

open WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
  Domains.Economics.FiniteMixtureIdentification

namespace DomainsTest.Economics.FiniteMixtureIdentification

-- With one type, `L` has the inverse whose only entry is `1`.
theorem L_mul_one {X : Type*} {T : ℕ} (q : ModelData X 1 T) (ξ : Fin (1 - 1) → X) :
    (baselineFiniteMixtureModel X 1).L T q ξ *
        (Matrix.of fun _ _ => 1 : Matrix (Option (Fin (1 - 1))) (Fin 1) ℝ) = 1 ∧
      (Matrix.of fun _ _ => 1 : Matrix (Option (Fin (1 - 1))) (Fin 1) ℝ) *
        (baselineFiniteMixtureModel X 1).L T q ξ = 1 := by
  have hL : ∀ m, (baselineFiniteMixtureModel X 1).L T q ξ m none = 1 := fun _ => rfl
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, hL, Subsingleton.elim i j]
    simp
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rcases i with _ | i
    · rcases j with _ | j
      · simp [hL]
      · exact j.elim0
    · exact i.elim0

-- With one type, the first identification result applies to every baseline model whose
-- probability of choosing `1` at some state in the first period is positive.
example {X : Type*} {T : ℕ} (hT : 3 ≤ T) {q q' : ModelData X 1 T}
    (hq : q ∈ (baselineFiniteMixtureModel X 1).models T)
    (hq' : q' ∈ (baselineFiniteMixtureModel X 1).models T) {k : X}
    (hk : 0 < (baselineFiniteMixtureModel X 1).lambdaStar T q 0 k)
    (hlaw : ∀ h, (baselineFiniteMixtureModel X 1).adjustedProbability 3 (by decide)
        (truncateModel X 1 T 3 hT q') h =
      (baselineFiniteMixtureModel X 1).adjustedProbability 3 (by decide)
        (truncateModel X 1 T 3 hT q) h) :
    q'.weights 0 = q.weights 0 ∧
      ∀ x, (baselineFiniteMixtureModel X 1).lambdaStar T q' 0 x =
          (baselineFiniteMixtureModel X 1).lambdaStar T q 0 x ∧
        (baselineFiniteMixtureModel X 1).lambda T q' 0 x =
          (baselineFiniteMixtureModel X 1).lambda T q 0 x := by
  obtain ⟨σ, hσ⟩ := (parameters_unique_of_three_periods X 1 T hT q hq).1
    ⟨Fin.elim0, Matrix.of fun _ _ => 1, L_mul_one q Fin.elim0⟩
    ⟨k, fun m => by rwa [Subsingleton.elim m 0], fun m n hmn => absurd (Subsingleton.elim m n) hmn⟩
    q' hq' hlaw
  have h0 : σ 0 = 0 := Subsingleton.elim _ _
  simpa [h0] using hσ 0

end DomainsTest.Economics.FiniteMixtureIdentification
