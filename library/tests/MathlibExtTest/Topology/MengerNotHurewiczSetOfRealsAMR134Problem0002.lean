/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002

/-! # A witness for the distinction between Menger and Hurewicz covers -/

namespace MathlibExtTest.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002

open Filter Set MathlibExt.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002Wanted

/-- For one sequence of open covers, a finite selection covers the witness collectively, while
every finite selection misses some point infinitely often. -/
example : ∃ (X : Set ℝ) (𝒰 : ℕ → Set (Set ℝ)),
    (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ 𝒰 n) ∧
    (∃ 𝓕 : ℕ → Finset (Set ℝ), (∀ n, (𝓕 n : Set (Set ℝ)) ⊆ 𝒰 n) ∧
      X ⊆ ⋃ n, ⋃₀ (𝓕 n : Set (Set ℝ))) ∧
    ∀ 𝓕 : ℕ → Finset (Set ℝ), (∀ n, (𝓕 n : Set (Set ℝ)) ⊆ 𝒰 n) →
      ∃ x ∈ X, ∃ᶠ n in atTop, x ∉ ⋃₀ (𝓕 n : Set (Set ℝ)) := by
  obtain ⟨X, hm, hn⟩ := existsMengerNotHurewicz_holds
  unfold IsHurewicz at hn
  push Not at hn
  obtain ⟨𝒰, h𝒰, hbad⟩ := hn
  exact ⟨X, 𝒰, h𝒰, hm 𝒰 h𝒰, hbad⟩

end MathlibExtTest.Topology.MengerNotHurewiczSetOfRealsAMR134Problem0002
