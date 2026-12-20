/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.AndrasfaiAutomorphisms
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open MetaMathlibExt SimpleGraph

-- The pentagon and the eight-vertex Möbius ladder correspond to indices 1 and 2,
-- not 2 and 3. Their dihedral groups have ten and sixteen elements, respectively.
example : Nat.card (andrasfaiGraph 1 ≃g andrasfaiGraph 1) = 10 ∧
    Nat.card (andrasfaiGraph 2 ≃g andrasfaiGraph 2) = 16 := by
  have count (k : ℕ) (hk : 1 ≤ k) : Nat.card (andrasfaiGraph k ≃g andrasfaiGraph k) =
      2 * (3 * k + 2) := by
    obtain ⟨e⟩ := andrasfaiGraph_aut_dihedral hk
    exact (Nat.card_congr e.toEquiv).trans DihedralGroup.nat_card
  exact ⟨count 1 (by decide), count 2 (by decide)⟩

-- A symmetry of the Möbius ladder fixing labels 2 and 3 fixes the whole graph. In
-- particular a different sign cannot be chosen at each of its eight vertices.
example (f : andrasfaiGraph 2 ≃g andrasfaiGraph 2) (h₂ : f 2 = 2) (h₃ : f 3 = 3) : f = 1 := by
  rcases andrasfaiGraph_aut_apply (by decide) f with h | h
  · rw [h 2] at h₂
    have hz : f 0 = 0 := by linear_combination h₂
    exact RelIso.ext fun x => by rw [h x, hz, zero_add, RelIso.one_apply]
  · rw [h 2] at h₂
    rw [h 3] at h₃
    have bad : (2 : ZMod 8) = 0 := by linear_combination h₂ - h₃
    exact absurd bad (by decide)

-- At index 0 the graph has just two vertices. Its automorphism group embeds in S₂,
-- so it cannot be isomorphic to Mathlib's dihedral group of order four.
example : ¬Nonempty ((andrasfaiGraph 0 ≃g andrasfaiGraph 0) ≃* DihedralGroup 2) := by
  rintro ⟨e⟩
  let forget (f : andrasfaiGraph 0 ≃g andrasfaiGraph 0) : Equiv.Perm (ZMod 2) := f.toEquiv
  have hinj : Function.Injective forget := fun _ _ he => RelIso.ext fun x => Equiv.congr_fun he x
  have h := Nat.card_le_card_of_injective forget hinj
  rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, ZMod.card] at h
  exact (by decide : ¬ 2 * 2 ≤ Nat.factorial 2) h
