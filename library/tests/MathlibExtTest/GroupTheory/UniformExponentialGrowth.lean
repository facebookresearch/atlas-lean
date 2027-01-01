/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.UniformExponentialGrowth

/-!
# Tests for uniform exponential growth

The trivial group does not have uniform exponential growth: the empty set generates it, every ball
has at most one element, so that growth rate is at most one and the infimum cannot exceed one.
-/

public section

open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted
open MathlibExt.GroupTheory.UniformExponentialGrowth

/-- The trivial group does not have uniform exponential growth. -/
example : ¬ HasUniformExponentialGrowth Unit := by
  rintro ⟨-, h⟩
  have hS : Subgroup.closure ((∅ : Finset Unit) : Set Unit) = ⊤ := Subsingleton.elim _ _
  have hb : BddBelow (Set.range fun T : {S : Finset Unit // Subgroup.closure (S : Set Unit) = ⊤} =>
      growthRate (finsetGenerators T.1 T.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact growthRate_nonneg _
  have hle := ciInf_le hb ⟨∅, hS⟩
  have hr : growthRate (finsetGenerators (∅ : Finset Unit) hS) ≤ 1 := by
    rw [growthRate]
    refine Filter.limsup_le_of_le ⟨0, fun a ha => ?_⟩ (Filter.Eventually.of_forall fun n => ?_)
    · obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ha
      exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (hn n le_rfl)
    · refine Real.rpow_le_one (Nat.cast_nonneg _) ?_ (by positivity)
      exact_mod_cast (Finite.card_subtype_le _).trans (by simp)
  exact absurd (h.trans_le (hle.trans hr)) (lt_irrefl 1)

/-- Uniform exponential growth bounds the growth rate of every finite generating set. -/
example {G : Type*} [Group G] (h : HasUniformExponentialGrowth G) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) : 1 < growthRate (finsetGenerators S hS) :=
  h.one_lt_growthRate S hS
