/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliquesExistsWorstCaseErrorTendstoZero

/-!
# Ring recovery from pairs with per-vertex noise one quarter

The pair threshold reduces to the ring threshold at parity error three eighths.
-/

namespace DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliquesExistsWorstCaseErrorTendstoZero

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
open scoped NNReal

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

example (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hr : ∀ᶠ n : ℕ in atTop, Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, 2 * ringThreshold n (3 / 8) ≤
      lwiseSampleSize (ringCliques n (r n) 2) (lam n)) :
    ∃ ψ : ∀ n : ℕ, (ringCliques n (r n) 2 → SampleList (Fin 2 → Bool)) → Fin n → Bool,
      Tendsto (fun n =>
        worstCaseError (lwiseLaw (ringCliques n (r n) 2) (lam n) quarter) (ψ n)) atTop (𝓝 0) := by
  apply ringCliques_exists_worstCaseError_tendsto_zero (ε := 1) (c := 1)
    (by norm_num) (by norm_num [quarter]) (by norm_num [quarter]) (by norm_num) (by norm_num)
  · simpa only [one_mul] using hr
  · filter_upwards [hm] with n hn
    rw [lwiseThreshold_two n (by norm_num [quarter]) (by norm_num [quarter])]
    norm_num [quarter] at hn ⊢
    exact hn

end DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliquesExistsWorstCaseErrorTendstoZero
