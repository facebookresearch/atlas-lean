/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Program

/-!
# A pair of lanes for a literal update

Each lane has three slots. Bring the two occupied slots together on the
left. In the packed representation, copying a bit first shifts the
higher bits to the right. Combining two bits closes the resulting gap.

A four-NAND exclusive-or circuit can keep either argument by copying
that argument first. Three such updates interchange the lanes. Even
when the literal is absent, the interchange connects the two inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes

open Patch Program

@[expose] public section

/-- Literal contribution of a slot, with no contribution from an empty slot. -/
def hit (s : Option Bool) (x : Bool) : Bool := s == some x

/-- One lane of the pair. -/
def width : ℤ := 36

/-- Common height of a complete two-lane program and a straight wire. -/
def height : ℤ := 852

/-- A two-slot operation after `i` wires, with `n - i - 1` wires to its right. -/
def op (c : Chip) (n i : ℕ) : List Chip :=
  List.replicate i .wire ++ [c] ++ List.replicate (n - i - 1) .wire ++
    List.replicate (5 - n) .blank

/-- For `i < n ≤ 5`, duplicate bit `i` among `n` bits packed to the left. -/
def copy (n i : ℕ) : List (List Chip) :=
  ((List.range' (i + 1) (n - i - 1)).reverse.map (op .right n)) ++ [op .fork n i]

/-- For `i + 1 < n ≤ 6`, replace bits `i` and `i + 1` among `n` packed bits by their NAND. -/
def combine (n i : ℕ) : List (List Chip) :=
  op .nand (n - 1) i :: (List.range' (i + 1) (n - i - 2)).map (op .left (n - 1))

/-- For `save` equal to zero or one, preserve that bit of a pair and replace
the other by their exclusive-or. -/
def update (save : ℕ) : List (List Chip) :=
  let j := 1 - save
  copy 2 save ++ copy 3 j ++ copy 4 (j + 2) ++ combine 5 (j + 1) ++ copy 4 (j + 1) ++
    combine 5 j ++ combine 4 (j + 1) ++ combine 3 j

/-- Update the accumulator in the left slot using the value on the right.
Retain a copy of that value for the subsequent interchange. -/
def literal : Option Bool → List (List Chip)
  | none => []
  | some s => copy 2 1 ++ copy 3 0 ++ combine 4 0 ++
    (if s then copy 3 1 ++ combine 4 1 else []) ++ combine 3 0

/-- Fill unused rows with straight wires, then pack the inputs, evaluate
the literal, interchange, and begin restoring the lane spacing. -/
def code (s : Option Bool) : List (List Chip) :=
  List.replicate (13 - (literal s).length) [.wire, .blank, .blank, .wire, .blank, .blank] ++
    [[.wire, .blank, .left, .blank, .blank], [.wire, .left, .blank, .blank, .blank]] ++
    literal s ++ update 1 ++ update 0 ++ update 1 ++ [[.wire, .right, .blank, .blank, .blank]]

/-- Last step in restoring the spacing between the lanes. -/
def restore : List Chip := [.wire, .blank, .right, .blank, .blank]

/-- Two physical lanes implementing a literal operation and interchange. -/
def pair (s : Option Bool) : Patch := grid restore (code s)

/-- A one-lane row carrying its bit unchanged. -/
def carry : List Chip := [.wire, .blank, .blank]

/-- Carry a bit past the full height of a pair. -/
def straight : Patch := grid carry (List.replicate 70 carry)

end

private theorem checked (s : Option Bool) : check restore (code s) := by
  rcases s with _ | (_ | _) <;> decide +kernel

private theorem straight_checked : check carry (List.replicate 70 carry) := by decide +kernel

/-- The literal patches are valid and every component reaches a boundary. -/
public theorem pair_covered (s : Option Bool) : (pair s).Covered := grid_covered (checked s)

/-- The straight patch is valid and every component reaches a boundary. -/
public theorem straight_covered : straight.Covered := grid_covered straight_checked

/-- The pair occupies two lanes and has matching exposed slots above and below. -/
public theorem pair_size (s : Option Bool) :
    (pair s).w = width + width ∧ (pair s).h = height ∧
      (pair s).ins = [2, width + 2] ∧ (pair s).outs = [2, width + 2] := by
  rcases s with _ | (_ | _) <;> decide +kernel

/-- The through wire occupies one lane and preserves its exposed slot. -/
public theorem straight_size : straight.w = width ∧ straight.h = height ∧
    straight.ins = [2] ∧ straight.outs = [2] := by decide +kernel

private theorem trace (s : Option Bool) (m : Mode) (a x : Bool) :
    run restore m (code s) [a, x] =
      match m with
      | .logic => some [x, a || hit s x]
      | .link => if a = x then some [a, a] else none := by
  rcases s with _ | (_ | _) <;> cases m <;> cases a <;> cases x <;> decide +kernel

private theorem through (m : Mode) (a : Bool) :
    run carry m (List.replicate 70 carry) [a] = some [a] := by
  cases m <;> cases a <;> decide +kernel

variable {x y : List Bool}

/-- The straight lane realizes the identity on one-bit words in either mode. -/
public theorem straight_rel (m : Mode) :
    straight.Rel m x y ↔ ∃ a, x = [a] ∧ y = [a] := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp
      (h.lengths.1.trans (by rw [straight_size.2.2.1]; rfl))
    exact ⟨a, rfl, Option.some.inj (((run_iff straight_checked).mp h).symm.trans (through m a))⟩
  · rintro ⟨a, rfl, rfl⟩
    exact (run_iff straight_checked).mpr (through m a)

/-- In computation mode the pair carries the variable left and the
updated accumulator right. -/
public theorem logic_pair (s : Option Bool) :
    (pair s).Rel .logic x y ↔ ∃ a b, x = [a, b] ∧ y = [b, a || hit s b] := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp
      (h.lengths.1.trans (by rw [(pair_size s).2.2.1]; rfl))
    exact ⟨a, b, rfl, Option.some.inj
      (((run_iff (checked s)).mp h).symm.trans (trace s .logic a b))⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact (run_iff (checked s)).mpr (trace s .logic a b)

/-- The two inputs and two outputs of every pair are connected, even
when the literal is absent. -/
public theorem link_pair (s : Option Bool) :
    (pair s).Rel .link x y ↔ ∃ b, x = [b, b] ∧ y = [b, b] := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp
      (h.lengths.1.trans (by rw [(pair_size s).2.2.1]; rfl))
    have he := (run_iff (checked s)).mp h
    rw [trace] at he
    by_cases hab : a = b
    · subst b
      exact ⟨a, rfl, by simpa using he.symm⟩
    · simp [hab] at he
  · rintro ⟨a, rfl, rfl⟩
    apply (run_iff (checked s)).mpr
    rw [trace]
    simp

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes
