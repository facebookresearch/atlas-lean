/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Streams

/-!
# Flattening a stream to ordinary factors

Each four-letter block becomes four factors. An unused suffix in a stock block
is filled with a fixed compatible triple of letters.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network

open Finset
open DualMatrixMultiplicationBoundsWanted.LeGallUrrutia (Accept Linked)

noncomputable section

variable (D : Network) (n d : ℕ)

/-- A cell is either a raw stock position or a step paired with a fresh slot. -/
abbrev Cell := D.RawStock n ⊕ Fin d × D.start.Slots n

/-- Storing four digits per cell takes `(initialCost + d * freeSlots) * n * 4` positions. -/
def length := (D.initialCost + d * freeSlots) * n * 4

/-- Identify digit positions with cells paired with two Boolean selectors. -/
def addresses : Fin (D.length n d) ≃ D.Cell n d × (Bool × Bool) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, D.raw_count, D.fresh_count]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, length]
    ring)).symm

/-- Use the first Boolean to select a pair and the second to select a digit within it. -/
def pick (x : Block) : Bool × Bool → Digit
  | (false, false) => x.1.1
  | (false, true) => x.1.2
  | (true, false) => x.2.1
  | (true, true) => x.2.2

private theorem pick_link (x y z : Block) :
    (∀ ij, Accept (pick x ij) (pick y ij) (pick z ij)) ↔ link 2 x y z := by
  simp only [Prod.forall, Bool.forall_bool, pick, link, Linked]

/-- Replace the second pair by two sixes only for the z face at level one. -/
def padded (k : ℕ) (s : Axis) (x : Block) : Block :=
  if s = Axis.z && k == 1 then (x.1, 6, 6) else x

private theorem padded_link {k : ℕ} (h : k = 1 ∨ k = 2) (x y z : Block) :
    link 2 (padded k .x (clear k x)) (padded k .y (clear k y)) (padded k .z (clear k z)) ↔
      link k x y z := by
  rcases h with rfl | rfl
  · have unit : Accept 0 0 6 := by decide
    exact and_iff_left ⟨unit, unit⟩
  · rfl

variable {D n d} {s : Axis}

/-- Read a fresh block directly or clear and pad a stock block according to its level and face. -/
def addressBlock (v : D.Stream n d s) : D.Cell n d → Block
  | .inl j => padded (D.source j.1.val).level s
      (clear (D.source j.1.val).level ((v.1 j.1).val j.2))
  | .inr j => v.2 j.1 j.2

/-- Read a digit of the stream by decoding its cell and selectors. -/
def flatten (v : D.Stream n d s) (i : Fin (D.length n d)) :=
  let j := D.addresses n d i
  pick (addressBlock v j.1) j.2

/-- Three flattened streams pass every digit test exactly when the stream stage relates them. -/
theorem flat_relation (x : D.Stream n d .x) (y : D.Stream n d .y) (z : D.Stream n d .z) :
    (∀ i, Accept (flatten x i) (flatten y i) (flatten z i)) ↔ (D.stepStage n d).rel x y z := by
  have lev (i : D.InternalRow) : (D.source i.val).level = 1 ∨ (D.source i.val).level = 2 := by
    have lo : 0 < (D.source i.val).level := (D.active (some i)).spec.1
    have hi := layers (D.lower i.val) (Row.shape_spec (Row.legal D.good (D.member i.val))).2.1
    omega
  let H (j : D.Cell n d) := link 2 (addressBlock x j) (addressBlock y j) (addressBlock z j)
  have all : (∀ i, Accept (flatten x i) (flatten y i) (flatten z i)) ↔ ∀ j, H j := by
    constructor
    · intro a j
      apply (pick_link _ _ _).mp
      intro k
      obtain ⟨i, hi⟩ := (D.addresses n d).surjective (j, k)
      have b := a i
      unfold flatten at b
      rw [hi] at b
      exact b
    · exact fun a i => (pick_link _ _ _).mpr (a (D.addresses n d i).1) (D.addresses n d i).2
  rw [all]
  constructor
  · exact fun h => ⟨fun i j => (padded_link (lev i) _ _ _).mp (h (.inl ⟨i, j⟩)),
      fun i j => h (.inr (i, j))⟩
  · rintro ⟨a, b⟩ (⟨i, j⟩ | ⟨i, j⟩)
    · exact (padded_link (lev i) _ _ _).mpr (a i j)
    · exact b i j

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network
