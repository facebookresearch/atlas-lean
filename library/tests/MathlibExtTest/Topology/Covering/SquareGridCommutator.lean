/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.SquareGridCommutator

noncomputable section
open Function Set Topology GridComb
namespace GridCombTest
local notation "Word" => FreeGroup Bool
local notation "Vertex" => (ℤ × ℤ)

example : periods.ker = commutator Word := periods_kernel
example : shift A = (1, 0) ∧ shift B = (0, 1) := ⟨shift_a, shift_b⟩
example (w : Word) : w ∈ commutator Word ↔ shift w = 0 := (shift_zero w).symm
example : FreeGroup Letters ≃* commutator Word := basis
example : Countable Letters ∧ Infinite Letters := countable_infinite

private def unitSquare : Letters := ⟨(1, 0), by decide⟩
private def leftSquare : Letters := ⟨(-1, -1), by decide⟩

example : (basis (FreeGroup.of unitSquare)).val = A * B * A⁻¹ * B⁻¹ := by
  rw [letter]; change B ^ (0 : ℤ) * A ^ (1 : ℤ) * B * A ^ (-(1 : ℤ)) * B ^ (0 - 1 : ℤ) = _
  simp
example : (basis (FreeGroup.of leftSquare)).val = B⁻¹ * A⁻¹ * B * A := by
  rw [letter]; change B ^ (-1 : ℤ) * A ^ (-1 : ℤ) * B * A ^ (-(-1) : ℤ) * B ^ (1 - 1 : ℤ) = _
  simp
example : (basis (FreeGroup.of unitSquare)).val ≠ (basis (FreeGroup.of leftSquare)).val := by
  intro h; have eq := distinct_words h
  have er := congrArg (fun d : Letters ↦ d.val.1) eq
  exact (by decide : (1 : ℤ) ≠ -1) er

example : IsCoveringMap projection := covering
example : IsQuotientCoveringMap projection (deck projection) := regular
example : PathConnectedSpace Grid := gridConnected
example : ContractibleSpace Comb := comb_contractible
example (z : Grid) : ∃ i : Bool, ∃ p : Vertex, ∃ t : unitInterval, z = leg i p 1 t :=
  grid_cover.2.2.2 z
example (p : Vertex) : (projected p).range = commutator (FundamentalGroup Rose hub) :=
  image_commutator p
example (p : Vertex) (s : ℤ) (t : unitInterval) :
    (leg true p s t).val = ((p.1 : ℝ), (p.2 : ℝ) + s * t.val) := (positive_leg p s t).2
example (p : Vertex) (x : Grid) : (deckGroup (Multiplicative.ofAdd p) • x).val =
    ((p.1 : ℝ) + x.val.1, (p.2 : ℝ) + x.val.2) := translate p x
example (p : Letters) :
    gridBasis (FreeGroup.of p) = FundamentalGroup.fromPath (.mk (chordLoop p)) :=
  grid_letter p
example (p : Letters) : projected 0 (gridBasis (FreeGroup.of p)) = (roseWords (chord p))⁻¹ := by
  rw [grid_letter, read_loop]
example (p : Vertex) (t : unitInterval) :
    (combPath p t).val.1 = 0 ∨ ∃ n : ℤ, (combPath p t).val.2 = n := comb_path_in p t

example (i : Bool) : roseWords (FreeGroup.of i) =
    (FundamentalGroup.fromPath (.mk (petal i)))⁻¹ := roseWords_of i

example (p : Letters) : chordLoop p = ((combPath p.val).trans (leg true p.val 1)).trans
    (combPath (advance true p.val 1)).symm := chordLoop_eq p

end GridCombTest
