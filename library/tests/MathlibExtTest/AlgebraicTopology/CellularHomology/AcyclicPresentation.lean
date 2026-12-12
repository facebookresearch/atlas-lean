/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.AcyclicFlagHomology

open AcyclicPresentation Cellular Polyhedron Flags Convexity
open CategoryTheory Limits

-- Free cancellation in the short rim does not change Hatcher's second attaching word.
example : spell FreeGroup.of (word true) = b ^ 3 * ((a*b)^2)⁻¹ := spell_rel true

-- The central power survives in the matrix cover, but not in its projective quotient.
example : power ≠ 1 ∧ projective power = 1 := by
  refine ⟨fun e => projective_image.2.2.2 ?_, projective_image.2.2.1⟩; rw [e, map_one]

-- The last pentagon side returns to its starting vertex; its source as a positive edge is there.
example : after true 4 = 1 ∧ source true 4 = 1 ∧ corner true 4 ≠ 1 := by decide +kernel

-- These integral coordinates distinguish the columns and their signs.
example : let x : Cellular.Pair ℤ := fun e => if e then 4 else -1
    boundary ℤ x false = -13 ∧ boundary ℤ x true = 7 ∧
    (filling ℤ).symm x false = -7 ∧ (filling ℤ).symm x true = -17 := by
  intro x; rw [(boundary_apply ..).1, (boundary_apply ..).2, (filling_read ..).1,
    (filling_read ..).2]; decide

-- No field or torsion-free coefficient hypothesis is needed.
example (n : ℕ) : IsZero ((reduced (ZMod 6)).homology n) := acyclic (ZMod 6) n

-- The abstract perfect group and the fundamental group of the actual quotient each have a
-- nonabelian finite image; their identification is not assumed.
example : Group.IsPerfect MarkedGroup ∧ Function.Surjective binary ∧
    Function.Surjective monodromy ∧ Nat.card Sheet = 120 :=
  ⟨inferInstance, binary_onto, noncontractible.1, card_sheet⟩

-- Every path upstairs with this endpoint yields a nontrivial based loop downstairs.
example (p : Path (vertex 1) (vertex (-1))) :
    (.of (.mk (projectedLoop p)) : FundamentalGroup Space root) ≠ 1 := by
  intro e; have h := read_loop p; rw [e, map_one] at h
  exact projective_image.2.2.2 (binary_power.trans (congrArg MulOpposite.unop h.symm))

-- At the final, backward side of the octagon the terminal ray is the ray at corner zero.
example : let f := flag (.inl 7) true
    triangle f (.inr (.inl 0,false)) = -1 ∧ triangle f (.inl (true,false)) = 1 := by
  decide +kernel

-- Flag coordinates identify a triangle boundary without losing its integral coefficient.
example (j : Rim) (t : Bool) : edgeBasis.symm (triangle (flag j t)) =
    Pi.single (.inr (j,t)) 1 := by
  apply edgeBasis.injective; rw [LinearEquiv.apply_symm_apply, edgeBasis_unit]; rfl

-- Interiors with different flag indices never project to the same point, even on different sheets.
example (s t : Sheet) (w : Δ) (hw : ∀ k, w.weights k ≠ 0) :
    project (chart s (flag (.inl 0) false) w) ≠ project (chart t (flag (.inl 0) true) w) := by
  intro h; exact Bool.false_ne_true (congrArg Prod.snd
    ((interior_iff s t (.inl 0,false) (.inl 0,true) w w hw).mp h).1)

example : IsZero (chains.homology 1) ∧ IsZero (chains.homology 2) ∧ ¬ ContractibleSpace Space :=
  ⟨acyclic_noncontractible.1 1, acyclic_noncontractible.1 2, acyclic_noncontractible.2⟩
