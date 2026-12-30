/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.SymmDiff

/-!
# Subset imbalance across a cut

Toggling membership on one side of a cut gives exact binomial multiplicities for the shifted
difference of the two intersection sizes.
-/

open scoped symmDiff

namespace Finset

/-- For a uniform subset, the count selected on one side of a cut plus the count not selected
on the other side has the binomial distribution on the whole vertex set.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 3.12)][draganic2025cyclic]. -/
public theorem card_filter_cut_imbalance {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (k : ℕ) :
    (Finset.univ.filter fun S : Finset V ↦ (S ∩ A).card + (Aᶜ \ S).card = k).card =
      (Fintype.card V).choose k := by
  have split (S : Finset V) : (S ∆ Aᶜ).card = (S ∩ A).card + (Aᶜ \ S).card := by
    have he : S ∆ Aᶜ = (S ∩ A) ∪ (Aᶜ \ S) := by ext v; simp [symmDiff_def]
    rw [he, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 (mem_inter.mp ha).1
  rw [← Finset.card_univ (α := V), ← Finset.card_powersetCard k]
  refine Finset.card_bij (fun S _ ↦ S ∆ Aᶜ) (fun S hS ↦ ?_) (fun S _ T _ h ↦ ?_) (fun T hT ↦ ?_)
  · exact mem_powersetCard.mpr ⟨subset_univ _, (split S).trans (mem_filter.mp hS).2⟩
  · simpa using congrArg (fun U : Finset V ↦ U ∆ Aᶜ) h
  · refine ⟨T ∆ Aᶜ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simpa only [← split, symmDiff_symmDiff_cancel_right] using (mem_powersetCard.mp hT).2

end Finset
