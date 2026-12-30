/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.GenericIdentifiability

/-! # Three binary variables and a grouped four-variable model -/

open WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted
open MvPolynomial

-- The three binary variables reach the inequality with equality for two classes.
example : ∃ P : LatentClassParams 2 3 (fun _ => 2), P.IsIdentifiableAt := by
  obtain ⟨Q, ⟨P, hp⟩, h⟩ := generic_identifiable 2 (fun _ : Fin 3 => 2) {0} {1} {2}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨P, h P hp⟩

-- With three classes the first block has four outcomes and the second only two.
-- This tests both sides of the minimum and the full conclusion on a polynomial complement.
example :
    let k : Fin 4 → ℕ := fun j => if j = 3 then 3 else 2
    ∃ Q : MvPolynomial (Fin 3 ⊕ (Σ j : Fin 4, Fin 3 × Fin (k j))) ℝ,
      (∃ P : LatentClassParams 3 4 k, eval P.coords Q ≠ 0) ∧
      ∀ P R : LatentClassParams 3 4 k, eval P.coords Q ≠ 0 → R.joint = P.joint →
        ∃ σ : Equiv.Perm (Fin 3), ∀ i, R.π i = P.π (σ i) ∧
          ∀ j u, R.M j i u = P.M j (σ i) u := by
  intro k
  obtain ⟨Q, hQ, h⟩ := generic_identifiable 3 k {0, 1} {2} {3}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold k; decide)
  exact ⟨Q, hQ, fun P R hp => h P hp R⟩
