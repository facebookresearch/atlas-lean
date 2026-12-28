/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.ZagierHoffmanPositiveCharTheoremA

namespace MathlibExtTest.NumberTheory.ZagierHoffmanPositiveCharTheoremA

open MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted.ZagierHoffmanPositiveChar

open scoped Classical in
private lemma rank_three (p : ℕ) [Fact p.Prime] {n : ℕ} (h : d (ZMod p) 3 = n) :
    Module.rank (RatFunc (ZMod p)) (𝒵 (ZMod p) 3) ≤ n := by
  rw [← h]
  exact (theorem_A (ZMod p) 3).2

local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Over five elements every composition of three is allowed.
open scoped Classical in
example : Module.rank (RatFunc (ZMod 5)) (𝒵 (ZMod 5) 3) ≤ 4 := by
  have h : d (ZMod 5) 3 = 4 := by
    rw [d.eq_1]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  simpa using rank_three _ h

-- At the field size the singleton drops out.
open scoped Classical in
example : Module.rank (RatFunc (ZMod 3)) (𝒵 (ZMod 3) 3) ≤ 3 := by
  have h : d (ZMod 3) 3 = 3 := by
    rw [d.eq_1]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  simpa using rank_three _ h

-- Above the field size the bound uses the recurrence.
open scoped Classical in
example : Module.rank (RatFunc (ZMod 2)) (𝒵 (ZMod 2) 3) ≤ 2 := by
  have h₁ : d (ZMod 2) 1 = 1 := by
    rw [d.eq_1]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have h₂ : d (ZMod 2) 2 = 1 := by
    rw [d.eq_1]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have h : d (ZMod 2) 3 = 2 := by
    rw [d.eq_1]
    simp [Nat.card_eq_fintype_card, ZMod.card, Finset.sum_range_succ, h₁, h₂]
  simpa using rank_three _ h

-- The pair (3, 2) violates both restrictions over two elements.
open scoped Classical in
example : ζ_A (ZMod 2) (fun i : Fin 2 => if i = 0 then 3 else 2) ∈
    Submodule.span (RatFunc (ZMod 2)) (𝒯 (ZMod 2) 5) := by
  have e := (theorem_A (ZMod 2) 5).1
  change 𝒵 (ZMod 2) 5 = Submodule.span (RatFunc (ZMod 2)) (𝒯 (ZMod 2) 5) at e
  rw [← e]
  apply Submodule.subset_span
  refine Set.mem_iUnion.mpr ⟨2, _, ?_, rfl⟩
  simp [𝔖_w, Fin.sum_univ_two]

end MathlibExtTest.NumberTheory.ZagierHoffmanPositiveCharTheoremA
