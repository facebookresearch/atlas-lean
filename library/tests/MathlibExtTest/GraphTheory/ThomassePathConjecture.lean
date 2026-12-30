/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ThomassePathConjecture

open MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted

-- A loop contributes a one-vertex cycle, not a path of length one.
example : HasGirth (⊤ : Digraph Unit) 1 := by
  refine ⟨le_rfl, ⟨fun _ ↦ (), fun i j _ ↦ Fin.ext (by omega), fun _ ↦ trivial⟩, ?_⟩
  intro m hm
  omega

example : ¬ HasDirPath (⊤ : Digraph Unit) 1 := by
  rintro ⟨p, hp, _⟩
  exact zero_ne_one (hp (Subsingleton.elim (p 0) (p 1)))

-- Two opposite arcs form a cycle of length two and a path of length one.
example : HasDirCycle (Digraph.mk (fun i j : Fin 2 ↦ i ≠ j)) 1 :=
  ⟨id, Function.injective_id, by change ∀ i : Fin 2, i ≠ i + 1; decide⟩

example : HasDirPath (Digraph.mk (fun i j : Fin 2 ↦ i ≠ j)) 1 :=
  ⟨id, Function.injective_id, by change ∀ i : Fin 1, i.castSucc ≠ i.succ; decide⟩

-- The refutation rules out the bound separately at each girth, including the endpoint.
example : ¬ ThomasseBoundForGirth 4 :=
  fun h ↦ thomassePathBoundForSomeGirthAtLeastFour_refuted ⟨4, le_rfl, h⟩

example (g : ℕ) (hg : 4 ≤ g) : ∃ (V : Type) (_ : Fintype V) (G : Digraph V),
    HasGirth G g ∧ ¬ HasDirPath G ((⨅ v : V, {w : V | G.Adj v w}.ncard) * (g - 1)) := by
  by_contra hn
  apply thomassePathBoundForSomeGirthAtLeastFour_refuted
  refine ⟨g, hg, ?_⟩
  intro V inst G hG
  by_contra hp
  exact hn ⟨V, inst, G, hG, hp⟩
