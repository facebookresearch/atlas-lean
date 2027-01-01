/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ShamirTrick

/-!
# Tests for polynomial-time Shamir root extraction
-/

namespace CSLibExtTest.ComputerScience.ShamirTrick

open Cslib.Crypto.PublicKey.RSA

private def w7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

-- One extractor gives a unit cube root and the same identities for an alternate pair.
example : ∃ r : ℕ, r < 7 ∧ (r : ZMod 7) ^ 3 = 6 ∧ IsUnit (r : ZMod 7) ∧
    ((6 : ZMod 7) ^ 3 * (↑(w7 ^ (-4 : ℤ)) : ZMod 7)) ^ 3 = 6 := by
  obtain ⟨extract, _, spec⟩ := exists_polyTime_shamir_trick
  obtain ⟨computed, allPairs⟩ := spec 7 (by decide) 3 2 (by decide) w7 6 (by decide)
  let unit : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩
  exact ⟨(extract (7, 3, 2, (w7 : ZMod 7).val, (6 : ZMod 7).val)).2.2,
    computed.2.1, computed.2.2.2.1, computed.2.2.2.2 unit.isUnit,
    (allPairs 3 4 (by decide)).1⟩

-- With zero first exponent the decoded coefficient must be negative.
example : ∃ r : ℕ, r < 7 ∧ (r : ZMod 7) = 2 := by
  obtain ⟨extract, _, spec⟩ := exists_polyTime_shamir_trick
  have h := (spec 7 (by decide) 0 1 (by decide) w7 1 (by decide)).1
  generalize he : extract (7, 0, 1, (w7 : ZMod 7).val, (1 : ZMod 7).val) = z at h
  rcases z with ⟨s, ⟨negative, magnitude⟩, r⟩
  dsimp only at h
  obtain ⟨hc, hr, hx, _, _⟩ := h
  have ht : (if negative then -(magnitude : ℤ) else (magnitude : ℤ)) = -1 := by
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_sub] at hc
    omega
  exact ⟨r, hr, by rw [hx, ht]; simp [w7]⟩

-- A zero second exponent permits a nonunit input and forces its representative.
example : ∃ r : ℕ, r < 15 ∧ (r : ZMod 15) = 3 ∧ ¬ IsUnit (r : ZMod 15) := by
  obtain ⟨extract, _, spec⟩ := exists_polyTime_shamir_trick
  have h := (spec 15 (by decide) 1 0 (by decide) 1 3 (by decide)).1
  generalize he : extract (15, 1, 0, (1 : ZMod 15).val, (3 : ZMod 15).val) = z at h
  rcases z with ⟨s, ⟨negative, magnitude⟩, r⟩
  obtain ⟨_, hr, _, hx, _⟩ := h
  rw [pow_one] at hx
  refine ⟨r, hr, hx, ?_⟩
  have h3 : ((3 : ℕ) : ZMod 15) = 3 := by decide
  rw [hx, ← h3, ZMod.isUnit_iff_coprime]
  decide

end CSLibExtTest.ComputerScience.ShamirTrick
