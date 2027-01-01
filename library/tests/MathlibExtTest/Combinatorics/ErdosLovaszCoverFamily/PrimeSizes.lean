/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.PrimeSizes

open MathlibExt.Combinatorics.ErdosLovaszCoverFamily

-- The factor of sixteen is necessary at odd orders and never occurs at even orders.
example : ∃ N : ℕ, ∀ n ≥ N, ∃ P Q : ℕ, n = 11 * P + Q ∧ P.Prime ∧
    (n % 2 = 1 → Q % 32 = 16) ∧ (n % 2 = 0 → Q % 2 = 1) := by
  obtain ⟨N, h⟩ := prime_sizes
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨P, Q, M, he, hp, hP, _, _, hc, hm⟩ := h n hn
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := (hc.coprime_dvd_right (show 2 ∣ 210 by decide)).odd_of_right
  exact ⟨P, Q, he, hp, by omega, by omega⟩
