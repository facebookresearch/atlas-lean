/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-!
# Unit jobs in slots of bounded capacity

Slot numbers start at zero. A slot label distinguishes the jobs processed together.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open UnitFlowShopPrecedenceMakespan (Prec)

/-- At most `m` jobs occupy any single slot. -/
def Fits {α : Type*} [Fintype α] (m : ℕ) (u : α → ℕ) : Prop :=
  ∀ t, (Finset.univ.filter fun j => u j = t).card ≤ m

/-- For a finite family of jobs with at most `m` per slot, there is a labeling by `Fin m`
that is injective within each slot. Apply `EdgeColoringWanted.multigraph_bounded_color`
with both endpoints of each job given by its slot. -/
theorem Fits.labels {α : Type*} [Fintype α] {m : ℕ} {u : α → ℕ} (h : Fits m u) :
    ∃ e : α → Fin m, ∀ i j, u i = u j → e i = e j → i = j := by
  have hd (t : Set.range u) :
      (Finset.univ.filter fun j => Set.rangeFactorization u j = t).card ≤ m := by
    simpa only [Subtype.ext_iff, Set.rangeFactorization] using h t.val
  obtain ⟨e, he, _⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.multigraph_bounded_color
      m (Set.range u) (Set.range u) α (Set.rangeFactorization u) (Set.rangeFactorization u) hd hd
  exact ⟨e, fun i j hij => he i j (Subtype.ext hij)⟩

/-- Jobs indexed by `Fin w.length` admit slots of capacity `m` with weighted completion
sum at most `K`. Each arc in `A` between two such indices requires strictly increasing
slots. Arcs with an out-of-range endpoint impose no constraint. -/
def Schedulable (m : ℕ) (w : List ℕ) (A : List (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∃ u : Fin w.length → ℕ, Fits m u ∧ (∀ i j, Prec A i j → u i < u j) ∧
    ∑ j, w.get j * (u j + 1) ≤ K

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
