/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GodsilMcKaySwitching
import Mathlib.Combinatorics.SimpleGraph.Maps

open SimpleGraph Finset

-- One switching cell {0,1,2,3}. Outside vertex 4 sees 0 and 1, vertex 5 sees 0 and 2,
-- and vertex 6 sees 0 and 3. The source is the claw with each edge subdivided once.
private def label (x : Fin 7) : Option Unit := if x < 4 then some () else none

private def arc (x y : Fin 7) : Prop := y.val ≥ 4 ∧ (x = 0 ∨ x.val + 3 = y.val)

private def start : SimpleGraph (Fin 7) := SimpleGraph.fromRel arc

private instance (x y : Fin 7) : Decidable (arc x y) := by unfold arc; infer_instance

private instance : DecidableRel start.Adj := by unfold start; infer_instance

-- The library makes no decidability assumptions on the cell labels or the adjacency relation.
-- Use their concrete finite decision procedures in the kernel computations below.
private def vertices {I : Type} [DecidableEq I] (c : Fin 7 → Option I) (i : I) :=
  univ.filter fun u => c u = some i

private def neighbors (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (x : Fin 7)
    (s : Finset (Fin 7)) := s.filter (G.Adj x)

private lemma vertices_eq {I : Type} [DecidableEq I] (c : Fin 7 → Option I) (i : I)
    (d : DecidablePred fun u => c u = some i) :
    @Finset.filter _ (fun u => c u = some i) d univ = vertices c i := by unfold vertices; congr

private lemma neighbors_eq (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (x : Fin 7)
    (s : Finset (Fin 7)) (d : DecidablePred (G.Adj x)) :
    @Finset.filter _ (G.Adj x) d s = neighbors G x s := by unfold neighbors; congr

private theorem valid : start.IsGodsilMcKayPartition label := by
  unfold IsGodsilMcKayPartition
  dsimp only
  simp only [vertices_eq, neighbors_eq]; decide +kernel

private noncomputable abbrev switched := start.godsilMcKaySwitch label

open Classical in
example : (start.adjMatrix ℚ).charpoly = (switched.adjMatrix ℚ).charpoly ∧
    (startᶜ.adjMatrix ℚ).charpoly = (switchedᶜ.adjMatrix ℚ).charpoly := by
  convert valid.charpoly_eq using 3 <;> congr 1

example (k : ℕ) : (∑ v, Nat.card {w : start.Walk v v // w.length = k}) =
    ∑ v, Nat.card {w : switched.Walk v v // w.length = k} := valid.closedWalks_eq k

-- After the switch the old center 0 is isolated: the new graph cannot be isomorphic to the old.
private lemma isolated : switched.IsIsolated 0 := by
  unfold switched IsIsolated godsilMcKaySwitch
  dsimp only
  simp only [vertices_eq, neighbors_eq]; decide +kernel

example : ¬ Nonempty (start ≃g switched) := by
  rintro ⟨e⟩
  obtain ⟨w, hw⟩ := (by decide +kernel : ∀ v, ∃ w, start.Adj v w) (e.symm 0)
  exact isolated (e w) (by simpa using e.map_rel_iff.mpr hw)

-- A genuine two-cell switch. The four-vertex cell and the two-vertex cell have a
-- biregular interface. Vertex six switches exactly half of each cell, independently.
private def twoCells (v : Fin 7) : Option Bool :=
  if v < 4 then some false else if v < 6 then some true else none

private def relation (x y : Fin 7) : Prop :=
  (x < 2 ∧ y = 4) ∨ (2 ≤ x ∧ x < 4 ∧ y = 5) ∨ ((x = 0 ∨ x = 2 ∨ x = 4) ∧ y = 6)

private def twoCellGraph := SimpleGraph.fromRel relation

private instance (x y : Fin 7) : Decidable (relation x y) := by unfold relation; infer_instance

private instance : DecidableRel twoCellGraph.Adj := by unfold twoCellGraph; infer_instance

example : twoCellGraph.IsGodsilMcKayPartition twoCells := by
  unfold IsGodsilMcKayPartition; dsimp only; simp only [vertices_eq, neighbors_eq]; decide +kernel

private noncomputable abbrev twoSwitched := twoCellGraph.godsilMcKaySwitch twoCells

example : twoSwitched.Adj 6 1 ∧ ¬ twoSwitched.Adj 6 4 ∧ twoSwitched.Adj 4 0 := by
  unfold twoSwitched godsilMcKaySwitch; dsimp only
  simp only [vertices_eq, neighbors_eq]; decide +kernel
