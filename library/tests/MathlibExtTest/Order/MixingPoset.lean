/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.MixingPoset
import all MathlibExt.Order.MixingPoset

public section

open MathlibExt.Order.MixingPoset

namespace MathlibExtTest.Order.MixingPoset

/-- The empty poset is `k`-mixing for every positive integer `k`. -/
example (k : ℕ+) : IsMixing Empty k := by
  -- Take every chain empty: they cover the empty poset, and every subset is empty.
  refine ⟨fun _ => ∅, fun _ => Set.subsingleton_empty.isChain, ?_, fun U => ?_⟩
  · ext x
    exact x.elim
  · simp [Set.eq_empty_of_isEmpty U]

/-- A one-point poset is `2`-mixing. -/
example : IsMixing Unit 2 := by
  -- Take both chains to be the whole poset.
  refine ⟨fun _ => Set.univ, fun _ => Set.subsingleton_univ.isChain,
    Set.eq_univ_of_forall fun _ => Set.mem_iUnion.2 ⟨⟨0, PNat.pos 2⟩, trivial⟩, fun U => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  · rw [hU.eq_univ]
    norm_num

/-- A one-point poset is not `1`-mixing. -/
example : ¬ IsMixing Unit 1 := by
  -- The whole poset would have to meet $2\sqrt 1 = 2$ chains, but there is only one.
  rintro ⟨C, -, -, h⟩
  have h1 := h Set.univ
  have hle : (({i | (C i ∩ Set.univ).Nonempty}).ncard : ℝ) ≤ 1 := by
    exact_mod_cast (Set.ncard_le_card _).trans (by simp)
  have h2 : 2 * Real.sqrt ((Set.univ : Set Unit).ncard : ℝ) = 2 := by simp
  linarith

end MathlibExtTest.Order.MixingPoset
