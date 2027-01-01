/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import MathlibExt.GroupTheory.BoundedPart

open Algebra.GrothendieckAddGroup BoundedPart

-- For e = 0 in the naturals the bounded part is proper.
example : (1 : ℕ) ∉ part 0 := by
  rw [mem_part_iff]
  simp [below]

-- In the completion of the part bounded by 1, zero precedes one but not conversely.
example : let u : part (1 : ℕ) := ⟨1, (tests 1).1⟩
    cmp 1 (of 0) (of u) ∧ ¬ cmp 1 (of u) (of 0) := by
  intro u
  obtain ⟨_, _, _, _, h⟩ := tests (1 : ℕ)
  constructor
  · exact (h 0 u).2.2.mpr ⟨1, Nat.one_pos, 1, rfl⟩
  · intro hle
    obtain ⟨k, _, z, hz⟩ := (h u 0).2.2.mp hle
    change 1 + k • (1 : ℕ) + z = 0 + k • (1 : ℕ) at hz
    omega

-- Translation by the absorbing top identifies two distinct representatives.
example : let e : WithTop ℕ := ⊤
    let u : part e := ⟨e, (tests e).1⟩
    u ≠ 0 ∧ of u = of 0 := by
  intro e u
  refine ⟨?_, ((tests e).2.2.2.2 u 0).1.mpr ⟨1, Nat.one_pos, ?_⟩⟩
  · intro h
    have htop : (⊤ : WithTop ℕ) = 0 := congrArg Subtype.val h
    simp at htop
  · change (⊤ : WithTop ℕ) + 1 • (⊤ : WithTop ℕ) = 0 + 1 • (⊤ : WithTop ℕ)
    simp [one_nsmul]
