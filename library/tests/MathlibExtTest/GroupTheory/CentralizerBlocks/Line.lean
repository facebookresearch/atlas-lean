/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Line

/-!
# Directed line tests
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {H V : Type} [Group H] [MulAction H V] {T : SimpleGraph V}

-- Negative indices use the preceding copy.
example (g : H) (v : ℤ → V) : Line.tile g 6 v (-1) = g⁻¹ • v 5 := by
  rw [show (-1 : ℤ) = 5 + (-1) * 6 by decide, Line.repeat_shift g (by decide), zpow_neg_one]
  change g⁻¹ • (g ^ ((5 : ℤ) / 6) • v (5 % 6)) = _
  simp

example (ht : T.IsTree) {f : V → V} (u : Line T f) : Function.Injective u.v := by
  intro i j hij
  have hi := u.iso ht i j
  rw [hij, SimpleGraph.dist_self] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp hi.symm)

-- In particular, a finite period returning the starting vertex cannot give a line.
example (ht : T.IsTree) (u : Line T id) : False :=
  u.no_fixed ht (fun _ _ ↦ rfl) (u.v 0) rfl

-- The shift subgroup contains the given translation, which has no order two.
example (ht : T.IsTree) (g : H) (u : Line T (g • ·)) : g ∈ u.shifts ∧ g * g ≠ 1 :=
  ⟨⟨u.k, u.period⟩, u.sq_ne_one ht⟩

end MathlibExt.GroupTheory.CentralizerBlocks
