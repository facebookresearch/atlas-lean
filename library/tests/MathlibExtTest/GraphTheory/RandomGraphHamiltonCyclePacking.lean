/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphHamiltonCyclePacking

/-!
# Tests for Hamilton cycle packing
-/

open Filter Topology unitInterval
open MathlibExt.GraphTheory.HamiltonCyclePacking
open MathlibExt.GraphTheory.RandomGraphHamiltonCyclePackingOWR4791Problem008Wanted

example {n : ℕ} (G : SimpleGraph (Fin n)) : HasEdgeDisjointHamiltonCycles G 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

example (m : ℕ) : HasEdgeDisjointHamiltonCycles (SimpleGraph.cycleGraph (m + 3)) 1 := by
  have h : HasHamPacking (SimpleGraph.cycleGraph (m + 3)) 1 := by
    refine ⟨fun _ => SimpleGraph.cycleGraph (m + 3), fun _ _ => ?_, fun _ => le_rfl,
      fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    exact ⟨_, _, SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle m⟩
  exact h.exists_walks (Nat.le_add_left 3 m)

example : HasHamPacking (⊥ : SimpleGraph (Fin 0)) 0 := hasHamPacking_zero _

example : ¬ HasEdgeDisjointHamiltonCycles (⊥ : SimpleGraph (Fin 0)) 1 := by
  rintro ⟨v, -⟩
  exact Fin.elim0 (v 0)

example (p : ℕ → I) : Tendsto (fun n => packProb n (p n)) atTop (𝓝 1) :=
  packing_tendsto p

open Classical in
example (p : ℕ → I) :
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) (p n)).real
      {G | HasEdgeDisjointHamiltonCycles G (G.minDegree / 2)}) atTop (𝓝 1) :=
  hamiltonCyclePacking_holds p
