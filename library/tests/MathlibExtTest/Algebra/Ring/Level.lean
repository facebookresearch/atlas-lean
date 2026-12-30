/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Ring.Level
import Mathlib.Algebra.Ring.Semireal.Defs

variable {A : Type*} [CommRing A] [Invertible (2 : A)]

example {n : ℕ} (hn : 0 < n) (a : Fin n → A) (ha : ∑ i, a i ^ 2 = -1) : Ring.level A ≤ n := by
  unfold Ring.level
  refine iInf_le_of_le ?_ ?_
  · exact ⟨n, hn, a, ha⟩
  · exact le_rfl

-- Even in the zero ring, the empty sum cannot lower the level to zero.
example (x : A) (hx : x ^ 2 = -1) : Ring.level A = 1 := by
  rw [Ring.level, ← Nat.cast_one (R := ℕ∞), ENat.iInf_eq_natCast_iff]
  refine ⟨⟨⟨1, Nat.one_pos, fun _ ↦ x, by simpa using hx⟩, rfl⟩, fun n ↦ ?_⟩
  exact_mod_cast n.property.1

example [IsSemireal A] : Ring.level A = ⊤ := by
  rw [Ring.level, ENat.iInf_natCast_eq_top]
  refine ⟨fun ⟨_, _, a, ha⟩ ↦ IsSemireal.not_isSumSq_neg_one A ?_⟩
  rw [← ha]
  exact IsSumSq.sum_sq Finset.univ a

variable {B : Type*} [CommRing B] [Invertible (2 : B)]

-- A homomorphism in each direction suffices; neither has to be an isomorphism.
example (f : A →+* B) (g : B →+* A) : Ring.level A = Ring.level B :=
  le_antisymm (Ring.level_le_of_hom g) (Ring.level_le_of_hom f)

-- Mapping to a ring of infinite level forces infinite level at the source.
example (f : A →+* B) (hb : Ring.level B = ⊤) : Ring.level A = ⊤ :=
  top_unique (hb ▸ Ring.level_le_of_hom f)

#print axioms Ring.level
