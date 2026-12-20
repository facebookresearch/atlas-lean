/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.PivotalCoalitions

/-!
# Tests for pivotal coalitions of each size from coalition counts

Compile-time checks for `PivotalCoalitions.pivotalCount_spec`: membership in the coalitions of a
given size for which a player is critical; for a quota `q` with `W < 2 * q` and `q ≤ W`, where `W`
is the total weight, and sizes `1 ≤ c ≤ n`, the count of those coalitions as a sum of coalition
counts and the injectivity of removing the player; a value of the size profile of the game
`[6; 4, 3, 1, 1, 1]`; and, in `[3; 2, 1, 1]`, the sum of coalition counts that gives the two
coalitions of two players for which the player of weight `2` is critical.
-/

public section

open PivotalCoalitions

namespace MathlibExtTest.ComputerScience.PivotalCoalitions

-- A coalition is counted when it has the given size, contains the player, wins, and loses without
-- the player.
example {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) (S : Finset (Fin n)) :
    S ∈ pivotalBin w i q c ↔
      S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q :=
  (pivotalCount_spec.1 n w i).1 q c S

-- The size-by-weight sum of coalition counts, for any weights, any quota with `W < 2 * q` and
-- `q ≤ W`, and `1 ≤ c ≤ n`.
example {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) (hW : (∑ j, w j) < 2 * q)
    (hq : q ≤ ∑ j, w j) (hc : 1 ≤ c) (hcn : c ≤ n) :
    pivotalCount w i q c =
      ∑ x ∈ Finset.Ico (q - w i) q, CoalitionCounts.coalitionCount w i x (c - 1) :=
  ((pivotalCount_spec.1 n w i).2 q hW hq).1 c hc hcn

-- Under the same conditions, two coalitions for which `i` is critical and that agree outside `i`
-- are equal.
example {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) (hW : (∑ j, w j) < 2 * q)
    (hq : q ≤ ∑ j, w j) (hc : 1 ≤ c) (hcn : c ≤ n) {S₁ S₂ : Finset (Fin n)}
    (h₁ : S₁ ∈ pivotalBin w i q c) (h₂ : S₂ ∈ pivotalBin w i q c)
    (h : S₁.erase i = S₂.erase i) : S₁ = S₂ :=
  (((pivotalCount_spec.1 n w i).2 q hW hq).2 c hc hcn).2 S₁ h₁ S₂ h₂ h

-- In `[6; 4, 3, 1, 1, 1]` the player of weight `4` is critical for six coalitions of three players.
example :
    pivotalCount (fun j : Fin 5 => if j = 0 then 4 else if j = 1 then 3 else 1) 0 6 3 = 6 := by
  simpa using (pivotalCount_spec.2.1 3).1

-- In `[3; 2, 1, 1]` the coalition counts over the weights `1` and `2` of single players other than
-- the player of weight `2` add up to `2`, the number of coalitions of two players for which that
-- player is critical.
example : ∑ x ∈ Finset.Ico 1 3,
    CoalitionCounts.coalitionCount (fun j : Fin 3 => if j = 0 then 2 else 1) 0 x 1 = 2 := by
  have h := ((pivotalCount_spec.1 3 (fun j : Fin 3 => if j = 0 then 2 else 1) 0).2 3
    (by decide) (by decide)).1 2 (by omega) (by omega)
  have ht := (pivotalCount_spec.2.2.1 2).1
  simp at h ht
  rw [← h, ht]

end MathlibExtTest.ComputerScience.PivotalCoalitions
