/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CayleyFlow
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Directed walks and bounded Cayley flows

Backtracking can be part of a directed walk. Traversing only the reverse edge gets the
endpoints wrong, and an off-tree edge cannot depend on itself.
-/

namespace MathlibExtTest.GroupTheory.CayleyFlow

open MathlibExt.GroupTheory.CayleyFlow SimpleGraph

variable {G : Type*} [Group G] {S : Setup G}

/-- Backtracking repeats the same directed edge, and both occurrences count. -/
example (e : Edge S) : path e [e, rev e, e] ∧ [e, rev e, e].length = 3 := by
  have h := ((rules S (fun a => [a])).1 e).2.1
  simp [path, List.isChain_cons, h, show (rev e).1 = target e from rfl]

/-- The reverse edge alone is not a path with the required endpoints. -/
example (e : Edge S) : ¬path e [rev e] := by
  intro h
  exact ((edges S).2 e).1 (Option.some.inj h.2.1).symm

/-- Traversing the reverse edge alone does not count as directed use of `e`. -/
example (e : Edge S) : ¬uses (fun _ => [rev e]) e e := by
  intro h
  have he : e = rev e := List.mem_singleton.mp h.2.2
  exact ((edges S).2 e).1 (congrArg Prod.fst he)

/-- Replacing a non-tree edge by itself violates well-foundedness. -/
example (e : Edge S) (he : ¬treeEdge e) : ¬flow (fun a : Edge S => [a]) := by
  intro h
  exact (wellFounded_iff_isEmpty_descending_chain.mp h.2.2).false
    ⟨fun _ => e, fun _ => .single ⟨he, he, by simp⟩⟩

private abbrev Two := Multiplicative (Fin 2)

private def a : Two := Multiplicative.ofAdd 1

private lemma cases_two (x : Two) : x = 1 ∨ x = a := by
  change (x.toAdd : Fin 2) = 0 ∨ x.toAdd = 1
  exact (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) x.toAdd

/-- The two-element group with its unique nonidentity generator has a single undirected edge. -/
private def two : Setup Two where
  X := {a}
  generates := by
    apply top_unique
    intro x _
    rcases cases_two x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  inverse := by
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_singleton.mpr (by decide)
  omitOne := by decide
  T := ⊤
  tree := by
    have ht : (mulCayley (↑({a} : Finset Two) : Set Two)).IsTree := by
      let f : mulCayley (↑({a} : Finset Two) : Set Two) ≃g pathGraph 2 :=
        { toEquiv := Multiplicative.toAdd
          map_rel_iff' := by
            intro u v
            rw [pathGraph_adj, mulCayley_adj']
            simp only [Finset.mem_coe, Finset.mem_singleton, exists_eq_left]
            rcases cases_two u with rfl | rfl <;> rcases cases_two v with rfl | rfl <;> decide }
      exact f.isTree_iff.mpr (isTree_pathGraph_add_one 1)
    exact ⟨fun _ => Set.mem_univ _,
      (Subgraph.spanningCoeEquivCoeOfSpanning ⊤ (fun _ => Set.mem_univ _)).isTree_iff.mp ht⟩

/-- On the two-element group the singleton replacement is a flow bounded by one. -/
example : bounded (fun e : Edge two => [e]) := by
  refine ⟨⟨fun e => by simp [path], fun _ _ => rfl, ?_⟩, 1, fun _ => le_rfl⟩
  apply WellFounded.transGen
  exact ⟨fun e => Acc.intro e fun b hb => (hb.1 ((edges two).2 b).2).elim⟩

end MathlibExtTest.GroupTheory.CayleyFlow
