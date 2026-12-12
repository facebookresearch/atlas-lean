/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.KernelListColoring

open SimpleGraph Digraph.SecondNeighborhood

-- A single arc from false to true. Its head, not its tail, absorbs the other vertex.
private def arc : Digraph Bool := ⟨fun x y => x = false ∧ y = true⟩

private lemma oriented : (⊤ : SimpleGraph Bool).IsOrientation arc.Adj := by
  constructor <;> intro x y <;> cases x <;> cases y <;> simp [arc]

private lemma perfect : arc.IsKernelPerfect := by
  intro S
  by_cases h : true ∈ S
  · refine ⟨{true}, Set.singleton_subset_iff.mpr h, ?_, ?_⟩
    · rintro u rfl v rfl; simp [arc]
    · intro u _ hu
      exact ⟨true, rfl, by cases u <;> simp_all [arc]⟩
  · exact ⟨S, Set.Subset.rfl, fun _ _ v hv ⟨_, e⟩ => h (e ▸ hv), fun _ hv hn => (hn hv).elim⟩

example : ¬ arc.IsKernelOn Set.univ {false} := by
  intro h
  obtain ⟨v, hv, hv'⟩ := h.2.2 true (Set.mem_univ _) (by decide)
  exact Bool.noConfusion hv'.1

private lemma degrees : outDegree arc false = 1 ∧ outDegree arc true = 0 := by
  have hs : outNeighborhood arc false = {true} := by ext; simp [outNeighborhood, arc]
  have he : outNeighborhood arc true = ∅ := by ext; simp [outNeighborhood, arc]
  simp [outDegree, hs, he]

-- The vertex of outdegree zero has one choice. The other has two; properness forces its color.
example : ∃ c : (⊤ : SimpleGraph Bool).Coloring ℕ, c true = 7 ∧ c false = 9 := by
  let L : Bool → Set ℕ := fun v => if v then {7} else {7, 9}
  have hL (v : Bool) : (outDegree arc v : ℕ∞) < (L v).encard := by
    cases v <;> simp [L, degrees.1, degrees.2,
      Set.encard_insert_of_notMem (by decide : (7 : ℕ) ∉ ({9} : Set ℕ))]
    exact_mod_cast (by decide : 1 < 1 + 1)
  obtain ⟨c, hc⟩ := oriented.exists_listColoring_of_kernelPerfect perfect L hL
  have ht : c true = 7 := hc true
  have hf : c false = 7 ∨ c false = 9 := hc false
  exact ⟨c, ht, hf.resolve_left fun h => c.valid (by decide : (⊤ : SimpleGraph Bool).Adj false true)
    (h.trans ht.symm)⟩

example : (⊤ : SimpleGraph Bool).IsListColorable 2 :=
  oriented.isListColorable_of_kernelPerfect perfect fun v => by
    cases v <;> simp [degrees.1, degrees.2]

-- The lists need not be finite: every natural number is available at both ends.
example : ∃ c : (⊤ : SimpleGraph Bool).Coloring ℕ, ∀ v, c v ∈ (Set.univ : Set ℕ) := by
  apply oriented.exists_listColoring_of_kernelPerfect perfect
  intro v
  rw [Set.Infinite.encard_eq Set.infinite_univ]
  exact ENat.natCast_lt_top _

-- No nonemptiness of either the vertex type or the palette is required.
example {D : Digraph Empty} {G : SimpleGraph Empty} (hD : G.IsOrientation D.Adj)
    (hk : D.IsKernelPerfect) (L : Empty → Set Empty) : ∃ c : G.Coloring Empty, ∀ v, c v ∈ L v :=
  hD.exists_listColoring_of_kernelPerfect hk L (fun v => v.elim)
