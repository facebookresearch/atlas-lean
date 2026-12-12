/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationGenetics.LiStephensVariationGraph
import Mathlib.Data.Fin.VecNotation

/-!
# Examples of the variation graph mosaic relabeling

Two copies of the path `[0, 1]` share both nodes. A third path `[2, 1]` enters the
last node by a different edge. That last node spells two base pairs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.PopulationGenetics.LiStephensVariationGraph

open Domains.Biology.PopulationGenetics.VariationGraphLiStephens
open Domains.Biology.PopulationGenetics.LiStephensVariationGraph

private def panel : Fin 3 → List ℕ := ![[0, 1], [0, 1], [2, 1]]
private def h (i : ℕ) := i
private def len (v : ℕ) := if v = 1 then 2 else 1
private def pos (i : Fin 3) (k : Fin 2) : Pos panel := (i, ⟨k, by decide +revert⟩)
private def trace (i j k : Fin 3) (r : Fin ((baseSteps h len 1).length + 1)) : Pos panel :=
  ![pos i 0, pos j 1, pos k 1] (Fin.cast (by decide) r)

private def switched : endingAt panel h len 1 (pos 0 1) := ⟨trace 1 2 0, by decide +kernel⟩

-- Only the two occurrences with a matching predecessor are interchanged. The
-- middle base, copied from the third path, stays put even inside the shared node.
example : (relabelMosaic panel h len (a := 0) (t := pos 1 1) (by decide) (by decide)
    switched).val = trace 0 2 1 := by decide +kernel

example : recombinations panel h len 1 switched.val = 2 := by decide

example : recombinations panel h len 1 (relabelMosaic panel h len (a := 0)
    (t := pos 1 1) (by decide) (by decide) switched).val = 2 := by
  rw [recombinations_relabelMosaic]
  decide

example : classSet panel h 0 1 = {pos 0 1, pos 1 1} ∧ classSet panel h 1 1 = {pos 2 1} := by
  decide

-- In a cyclic reference, two visits by the same haplotype can start different maximal matches.
example : (activeClasses (fun _ : Fin 1 => [0, 0]) (fun _ => (0 : ℕ)) 1).card = 2 := by decide

-- At a new left boundary the old prefix is not relabeled. The two paths that visit
-- node 1 have different predecessors, neither of which is the query's node 0.
private def other : Fin 3 → List ℕ := ![[2, 1], [3, 1], [0, 4]]
private def op (i : Fin 3) (k : Fin 2) : Pos other := (i, ⟨k, by decide +revert⟩)
private def suffixTrace (i j : Fin 3) (r : Fin ((baseSteps h len 1).length + 1)) : Pos other :=
  ![op 2 0, op i 1, op j 1] (Fin.cast (by decide) r)

example : (relabelMosaic other h len (a := 1) (s := op 0 1) (t := op 1 1)
    (by decide) (by decide) ⟨suffixTrace 1 0, by decide +kernel⟩).val = suffixTrace 0 1 := by
  decide +kernel

example : forwardRow panel h len (1 / 2 : ℚ) 0 (fun _ => 1) 0 = 11 / 4 ∧
    forwardRow panel h len (1 / 2 : ℚ) 0 (fun _ => 1) 1 = 5 / 2 := by decide +kernel

private def graph : VariationGraph ℕ where
  label v := if v = 1 then [1, 2] else [if v = 2 then 2 else 0]
  nonempty_label v := by split <;> simp
  edge _ _ := True
  edge_symm := fun _ _ _ => trivial

private def path (v : ℕ) : graph.Path :=
  ⟨[(v, false), (1, false)], by simp [graph]⟩
private def refs : Fin 3 → graph.Path := ![path 0, path 0, path 2]

example : graph.spell (path 0) = [0, 1, 2] := by decide
example : graph.spell ⟨[(0, true)], by simp⟩ = [3] := by decide

-- The uncompressed sum has 18 mosaics. The compressed sum has two classes of
-- multiplicities 2 and 1, and gives the same nonzero rational likelihood.
example : graphLikelihood graph refs (path 0) ⟨1, by decide⟩ (1 / 4 : ℚ) = 1 := by decide +kernel

example : graph.LocalEdits 1 {(path 2, path 0)} (path 2).val (path 0).val := by
  refine ⟨[((path 2).val, (path 0).val)], by simp, by simp, ?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  refine Or.inr ⟨(path 2, path 0), rfl, ?_, rfl⟩
  exact ⟨[], [1, 2], [2], [0], by decide, by decide, by decide, by decide, by decide, Or.inl rfl⟩

-- A semantic reference implementation of the index interface, deliberately not a fast index.
private def index : IntervalIndex panel (Finset (Pos panel)) where
  entries c := c
  bounds c := (0, c.card)
  width_eq _ := Nat.sub_zero _
  single := positionsOn panel
  single_spec _ := rfl
  extend c v := Finset.univ.filter fun o =>
    nodeAt panel o = some v ∧ 0 < o.2.val ∧ prevPos panel o ∈ c
  extend_spec _ _ _ := by simp

example : (index.bounds (searchInterval panel h index 0 1)).2 = 2 ∧
    (index.bounds (searchInterval panel h index 1 0)).2 = 3 := by decide

-- At cutoff zero no nontrivial allele change, even an indel, is short.
example : ¬ graph.ShortAllele 0 (path 2) (path 0) := by
  rintro ⟨_, _, x, y, -, -, hne, hx, hy, -⟩
  exact hne ((List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)).trans
    (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hy)).symm)

-- An extra traversal of the same oriented node has a one-base insertion in the spelling.
example : graph.ShortAllele 1 ⟨[(0, false)], by simp⟩
    ⟨[(0, false), (0, false)], by simp [graph]⟩ := by
  exact ⟨[0], [], [], [0], by decide, by decide, by decide, by decide, by decide,
    Or.inr (Or.inl rfl)⟩

end DomainsTest.Biology.PopulationGenetics.LiStephensVariationGraph
