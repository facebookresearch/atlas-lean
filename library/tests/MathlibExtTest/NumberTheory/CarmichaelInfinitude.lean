/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelInfinitude

namespace MathlibExtTest.NumberTheory.CarmichaelInfinitude

open MathlibExt.NumberTheory.CarmichaelInfinitudeWanted

example (B : ℕ) : ∃ n > B, Squarefree n ∧ ¬ n.Prime ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  obtain ⟨n, hn, hB⟩ := infinite_carmichael_numbers.exists_gt B
  change Nat.IsCarmichaelNumber n at hn
  obtain ⟨hs, hd, hp⟩ := (Nat.isCarmichaelNumber_iff_korselt n hn.1).mp hn
  exact ⟨n, hB, hs, hp, hd⟩

example : ∃ n : ℕ, 8911 < n ∧ ¬ n.Prime ∧ 2 ^ n ≡ 2 [MOD n] ∧ 3 ^ n ≡ 3 [MOD n] := by
  obtain ⟨n, ⟨_, hp, h⟩, hn⟩ := infinite_carmichael_numbers.exists_gt 8911
  exact ⟨n, hn, hp, h 2, h 3⟩

end MathlibExtTest.NumberTheory.CarmichaelInfinitude
