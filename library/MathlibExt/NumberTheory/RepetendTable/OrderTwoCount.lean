/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Counting units of order two

The units `u` of `ZMod n` with `u ^ 2 = 1` form a subgroup in which every element has order a
power of two, so its order is a power of two. The units of order two are those elements other than
the identity.
-/

public section

namespace MetaMathlibExt

/-- **Elements of order two modulo $n$.** For every $n \ge 1$, the number of elements of
multiplicative order $2$ in $(\mathbb{Z}/n\mathbb{Z})^\times$ is $2^k - 1$ for some natural
number $k$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 6 (`integers-2025-A26-cor-6`). -/
theorem card_orderOf_eq_two_eq_two_pow_sub_one (n : ℕ) [NeZero n] :
    ∃ k : ℕ, (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 2).card = 2 ^ k - 1 := by
  classical
  -- The units with `u ^ 2 = 1` form a subgroup, which is a `2`-group.
  have hp : IsPGroup 2 (rootsOfUnity 2 (ZMod n)) := fun g ↦
    ⟨1, Subtype.ext (by simpa using (mem_rootsOfUnity 2 _).1 g.2)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hp
  refine ⟨k, ?_⟩
  have hsub : (Finset.univ.filter fun u : (ZMod n)ˣ => u ^ 2 = 1).card = 2 ^ k := by
    rw [← hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun u _ ↦ (mem_rootsOfUnity 2 u).symm)
  have hone : 1 ∈ (Finset.univ.filter fun u : (ZMod n)ˣ => u ^ 2 = 1) := by simp
  have hfilt : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 2) =
      (Finset.univ.filter fun u : (ZMod n)ˣ => u ^ 2 = 1).erase 1 := by
    ext u
    simp [orderOf_eq_prime_iff, and_comm]
  rw [hfilt, Finset.card_erase_of_mem hone, hsub]

end MetaMathlibExt
