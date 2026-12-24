/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HastingsTilman
import Mathlib.Tactic.Ring

/-! Tests for the Hastings–Tilman competition–colonization model: the best competitor follows
the Levins equation whatever the others do, a single species is the Levins model, an absent
species stays absent, and the empty landscape is an equilibrium. -/

namespace DomainsTest.Biology.Ecology.HastingsTilman

open WantedExt.Biology.HastingsTilmanWanted

/-- The best competitor, species `0`, follows the Levins equation `c p (1 - p) - m p` whatever
the other species do. -/
example (n : ℕ) (c m : Fin (n + 1) → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i)
    (p : Occupancy (n + 1)) :
    (hastingsTilman (n + 1) (Nat.le_add_left 1 n) c m hc hm).val p 0 =
      c 0 * p.val 0 * (1 - p.val 0) - m 0 * p.val 0 := by
  have h0 : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
  rw [(hastingsTilman (n + 1) (Nat.le_add_left 1 n) c m hc hm).2]
  simp [h0]

/-- A species absent from every patch stays absent: its component of the field is `0`. -/
example (n : ℕ) (hn : 1 ≤ n) (c m : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i)
    (p : Occupancy n) (i : Fin n) (hi : p.val i = 0) :
    (hastingsTilman n hn c m hc hm).val p i = 0 := by
  rw [(hastingsTilman n hn c m hc hm).2, hi]
  ring

/-- The empty landscape is an equilibrium. -/
example (n : ℕ) (hn : 1 ≤ n) (c m : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i) :
    (hastingsTilman n hn c m hc hm).val ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩ = 0 := by
  funext i
  rw [(hastingsTilman n hn c m hc hm).2]
  simp

/-- With two species, the weaker species `1` colonizes the patches that neither occupies and
loses its patches to extinction and to colonization by species `0`. -/
example (c m : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i) (p : Occupancy 2) :
    (hastingsTilman 2 (by norm_num) c m hc hm).val p 1 =
      c 1 * p.val 1 * (1 - p.val 0 - p.val 1) - m 1 * p.val 1 - c 0 * p.val 0 * p.val 1 := by
  have h1 : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
  have h2 : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [(hastingsTilman 2 (by norm_num) c m hc hm).2, h1, h2, Finset.sum_pair (by decide),
    Finset.sum_singleton]
  ring

end DomainsTest.Biology.Ecology.HastingsTilman
