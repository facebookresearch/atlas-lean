/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LCARelevant

/-! # Two incomparable roots with the same descendant leaves -/

open Relation Phylogenetics.LCA
open WantedExt.Biology.PhylogeneticShapleyWanted (descendantTaxa)

namespace Phylogenetics.LCATest

-- Each root points to both sinks. There is no arc between the roots.
private def twinRoots : Digraph (Bool × Bool) := ⟨fun v w => v.1 = true ∧ w.1 = false⟩

private def twinRootLabels (x : Bool) := (false, x)

private theorem twinRoots_reach {v w} (p : TransGen twinRoots.Adj v w) : twinRoots.Adj v w := by
  induction p with
  | single e => exact e
  | tail _ e ih => exact ⟨ih.1, e.2⟩

private theorem twinRoots_acyclic : twinRoots.IsAcyclic := by
  intro v p
  obtain ⟨h, k⟩ := twinRoots_reach p
  exact Bool.false_ne_true (k.symm.trans h)

private theorem twinRoots_sinks :
    Set.range twinRootLabels = {v | ∀ w, ¬ twinRoots.Adj v w} := by
  ext ⟨a, b⟩
  cases a <;> simp [twinRootLabels, twinRoots]

private theorem twinRoots_clusters (a b : Bool) :
    descendantTaxa twinRoots twinRootLabels (a, b) = if a then Finset.univ else {b} := by
  ext x
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton]
    constructor
    · intro p
      rcases p.cases_head with he | ⟨_, e, -⟩
      · exact congrArg Prod.snd he.symm
      · exact (Bool.false_ne_true e.1).elim
    · rintro rfl
      exact .refl
  · exact iff_of_true (.single ⟨rfl, rfl⟩) (by simp)

-- No empty witness; a single leaf witnesses its own unique minimal ancestor.
example : ¬ IsLCA twinRoots twinRootLabels ∅ (true, false) :=
  fun h => h.nonempty.ne_empty rfl

example (x : Bool) : IsUniqueLCA twinRoots twinRootLabels {x} (false, x) := by
  have hminimal : IsLCA twinRoots twinRootLabels {x} (false, x) := by
    refine ⟨Finset.singleton_nonempty x, by simp [twinRoots_clusters], fun w p _ => ?_⟩
    rcases p.cases_head with e | ⟨_, e, -⟩
    · exact e.symm
    · exact (Bool.false_ne_true e.1).elim
  refine ⟨hminimal, fun w hw => ?_⟩
  have hx := Finset.singleton_subset_iff.mp hw.common
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact (hw.minimal _ hx hminimal.common).symm

-- Both roots can be minimal common ancestors, but neither can be a unique one.
example : (∀ v, ∃ A, IsLCA twinRoots twinRootLabels A v) ∧
    ¬ (∀ v, ∃ A, IsUniqueLCA twinRoots twinRootLabels A v) := by
  have h := lcaRelevant_characterization twinRoots twinRoots_acyclic twinRootLabels
    (fun _ _ e => congrArg Prod.snd e) twinRoots_sinks
  constructor
  · apply h.2.1.mpr
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨rfl : a = true, rfl : c = false⟩ he
    have hcard := congrArg Finset.card he
    simp [twinRoots_clusters] at hcard
  · intro hu
    have hi := (h.2.2.2.2.1.mp hu).2
    have he : (true, false) = (true, true) := hi (by simp [twinRoots_clusters])
    exact Bool.false_ne_true (congrArg Prod.snd he)

-- Realization does not require the entire label set to be a cluster.
example : ∃ (W : Type) (H : Digraph W) (g : Bool → W),
    H.IsAcyclic ∧ (∀ v, ∃ A, IsUniqueLCA H g A v) ∧
    Set.range (descendantTaxa H g) = Set.range (fun x : Bool => ({x} : Finset Bool)) := by
  have h := lcaRelevant_characterization twinRoots twinRoots_acyclic twinRootLabels
    (fun _ _ e => congrArg Prod.snd e) twinRoots_sinks
  obtain ⟨W, _, _, H, g, ha, -, -, -, hu, he⟩ := h.2.2.2.2.2.2.2.2
    (Set.range fun x : Bool => ({x} : Finset Bool)) (fun x => ⟨x, rfl⟩) (by simp)
  exact ⟨W, H, g, ha, hu, he⟩

end Phylogenetics.LCATest
