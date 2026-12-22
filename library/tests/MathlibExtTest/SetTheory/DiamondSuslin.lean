/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.DiamondSuslin

open Cardinal MetaMathlibExt

universe u

-- A tree of size at least ℵ₁ with countable levels and countable homogeneous subsets.
example (h : Diamond (ℵ₁ : Cardinal.{u})) :
    ∃ (α : Type u) (_ : PartialOrder α) (_ : WellFoundedLT α),
      IsTree α ∧ ℵ₁ ≤ #α ∧
      (∀ x : α, WellFounded.rank LT.lt x < (ℵ₁ : Cardinal.{u}).ord) ∧
      (∀ a < (ℵ₁ : Cardinal.{u}).ord, (level α a).Countable) ∧
      ∀ s : Set α, IsChain (· ≤ ·) s ∨ IsAntichain (· ≤ ·) s → s.Countable := by
  obtain ⟨α, po, wf, ⟨⟨ht, bound, levels⟩, chains⟩, anti⟩ :=
    diamond_aleph_one_implies_exists_suslin_tree h
  refine ⟨α, po, wf, ht, ?_, ?_, ?_, ?_⟩
  · let W := (ℵ₁ : Cardinal.{u}).ord.ToType
    have pick (i : W) : ∃ x : α, WellFounded.rank LT.lt x = Ordinal.typein LT.lt i :=
      (levels _ (Ordinal.typein_lt_self i)).1
    choose f hf using pick
    have hi : Function.Injective f := by
      intro i j e
      apply Ordinal.typein_injective LT.lt
      rw [← hf, ← hf, e]
    exact (mk_ord_toType _).symm.trans_le (mk_le_of_injective hi)
  · intro x
    obtain ⟨a, ha, hx⟩ := bound x
    exact (show WellFounded.rank LT.lt x = a from hx).trans_lt ha
  · intro a ha
    exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (levels a ha).2)
  · intro s hs
    exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hs.elim (chains s) (anti s)))
