/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Literals

/-!
# A planar NAND gate

The outer rows distribute the two inputs and collect the output. The middle row
enforces the three clauses `a ∨ z`, `¬a ∨ ¬z ∨ ¬b` and `z ∨ b`. All coordinates
are zero-based, including the one blank column at either end of the middle row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- Place a block of height one between two runs of blank tiles of widths `l` and `r`. -/
def padRow (p : Block) (l r : ℕ) := ((blanks l).beside p).beside (blanks r)

/-- A list of contacts extended on the left and right by the prescribed numbers of
absent contacts. -/
def padContacts (l r : ℕ) (u : Contacts) :=
  List.replicate l none ++ u ++ List.replicate r none

/-- Padding a block of height one adds absent contacts on each side of both interfaces. -/
theorem Realizes.padRow {p : Block} {R : Contacts → Contacts → Prop} (h : p.Realizes R)
    (he : p.height = 1) (l r : ℕ) :
    (p.padRow l r).Realizes (fun u v =>
      ∃ a b, R a b ∧ u = padContacts l r a ∧ v = padContacts l r b) := by
  refine (((blanks_realizes l).beside h he.symm).beside (blanks_realizes r) rfl).congr ?_
  intro u v
  constructor
  · rintro ⟨_, _, _, _, ⟨_, _, a, b, ⟨rfl, rfl⟩, hab, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨a, b, hab, rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨_, _, _, _, ⟨_, _, a, b, ⟨rfl, rfl⟩, hab, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Row of two input bars, entering at 5 and 13 and exiting at 2, 7, 11 and 16. -/
def inputs : Block :=
  ((bus 6 (fun j => j == 3) (fun j => j == 0 || j == 5)).padRow 2 3).beside
    ((bus 6 (fun j => j == 2) (fun j => j == 0 || j == 5)).padRow 0 2)

/-- The row of three disjoint clause spans, in columns 1–5, 6–12 and 13–17. -/
def clauses : Block :=
  (((eitherRow true).beside negativeRow).beside (eitherRow false)).padRow 1 1

/-- The output bar joins columns 4, 9 and 14 and exits at column 9. -/
def output : Block :=
  (bus 11 (fun j => j == 0 || j == 5 || j == 10) (fun j => j == 5)).padRow 4 4

/-- The 19-column, three-row NAND block. -/
def nand : Block := (inputs.stack clauses).stack output

/-- The two input contacts of the NAND block, at columns 5 and 13. -/
def nandInputs (a b : Bool) : Contacts :=
  padContacts 5 5 ([some a] ++ List.replicate 7 none ++ [some b])

/-- The single output contact of the NAND block, at column 9. -/
def nandOutput (z : Bool) : Contacts := padContacts 9 9 [some z]

private def innerInputs (a c d b : Bool) : Contacts :=
  [none, none, some a, none, none, none, none, some c, none, none,
    none, some d, none, none, none, none, some b, none, none]

private def innerOutput (u v t : Bool) : Contacts :=
  [none, none, none, none, some u, none, none, none, none, some v,
    none, none, none, none, some t, none, none, none, none]

private theorem inputs_realizes : inputs.Realizes (fun i o =>
    ∃ a b, i = nandInputs a b ∧ o = innerInputs a a b b) := by
  have h₁ := bus_realizes (w := 6) (n := fun j => j == 3) (d := fun j => j == 0 || j == 5)
    (by decide) (by decide)
  have h₂ := bus_realizes (w := 6) (n := fun j => j == 2) (d := fun j => j == 0 || j == 5)
    (by decide) (by decide)
  apply ((h₁.padRow rfl 2 3).beside (h₂.padRow rfl 0 2) rfl).congr
  intro i o
  constructor
  · rintro ⟨_, _, _, _, ⟨_, _, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨_, _, ⟨b, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨a, b, rfl, rfl⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨_, _, _, _, ⟨_, _, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨_, _, ⟨b, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

private theorem clauses_realizes : clauses.Realizes (fun i o =>
    ∃ a b c d u v t : Bool, (a ∨ u) ∧ (c = false ∨ v = false ∨ d = false) ∧
      (t ∨ b) ∧ i = innerInputs a c d b ∧ o = innerOutput u v t) := by
  have h := ((either_realizes true).beside negative_realizes rfl).beside
    (either_realizes false) rfl
  apply (h.padRow rfl 1 1).congr
  intro i o
  constructor
  · rintro ⟨_, _, ⟨_, _, _, _, ⟨_, _, _, _, ⟨a, u, ha, rfl, rfl⟩,
      ⟨c, v, d, hc, rfl, rfl⟩, rfl, rfl⟩, ⟨t, b, ht, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨a, b, c, d, u, v, t, ha, hc, ht, rfl, rfl⟩
  · rintro ⟨a, b, c, d, u, v, t, ha, hc, ht, rfl, rfl⟩
    exact ⟨_, _, ⟨_, _, _, _, ⟨_, _, _, _, ⟨a, u, ha, rfl, rfl⟩,
      ⟨c, v, d, hc, rfl, rfl⟩, rfl, rfl⟩, ⟨t, b, ht, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

private theorem output_realizes : output.Realizes (fun i o =>
    ∃ z, i = innerOutput z z z ∧ o = nandOutput z) := by
  have h := bus_realizes (w := 11) (n := fun j => j == 0 || j == 5 || j == 10)
    (d := fun j => j == 5) (by decide) (by decide)
  apply (h.padRow rfl 4 4).congr
  intro i o
  constructor
  · rintro ⟨_, _, ⟨z, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨z, rfl, rfl⟩
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨_, _, ⟨z, rfl, rfl⟩, rfl, rfl⟩

private theorem joined : (inputs.stack clauses).Realizes (fun i o =>
    ∃ a b u v t : Bool, (a ∨ u) ∧ (a = false ∨ v = false ∨ b = false) ∧
      (t ∨ b) ∧ i = nandInputs a b ∧ o = innerOutput u v t) := by
  have h := inputs_realizes.stack clauses_realizes rfl (by
    rintro _ _ _ _ ⟨a, b, rfl, rfl⟩ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
    rfl)
  apply h.congr
  intro i o
  constructor
  · rintro ⟨_, ⟨a, b, rfl, rfl⟩, ⟨a', b', c, d, u, v, t, ha, hc, ht, e, rfl⟩⟩
    simp only [innerInputs, List.cons.injEq, Option.some.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨_, _, u, v, t, ha, hc, ht, rfl, rfl⟩
  · rintro ⟨a, b, u, v, t, ha, hc, ht, rfl, rfl⟩
    exact ⟨_, ⟨a, b, rfl, rfl⟩, a, b, a, b, u, v, t, ha, hc, ht, rfl, rfl⟩

/-- The NAND block accepts exactly the inputs at 5 and 13 and the output at 9 equal
to the negation of their conjunction. All other contacts are absent. -/
theorem nand_realizes : nand.Realizes (fun i o =>
    ∃ a b, i = nandInputs a b ∧ o = nandOutput (!(a && b))) := by
  have truth : ∀ a b z : Bool, ((a ∨ z) ∧ (a = false ∨ z = false ∨ b = false) ∧
      (z ∨ b)) ↔ z = !(a && b) := by decide
  have h := joined.stack output_realizes rfl (by
    rintro _ _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    rfl)
  apply h.congr
  intro i o
  constructor
  · rintro ⟨_, ⟨a, b, u, v, t, ha, hc, ht, rfl, rfl⟩, ⟨z, e, rfl⟩⟩
    simp only [innerOutput, List.cons.injEq, Option.some.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨a, b, rfl, congrArg nandOutput ((truth a b _).mp ⟨ha, hc, ht⟩)⟩
  · rintro ⟨a, b, rfl, rfl⟩
    let z := !(a && b)
    obtain ⟨ha, hc, ht⟩ := (truth a b z).mpr rfl
    exact ⟨_, ⟨a, b, z, z, z, ha, hc, ht, rfl, rfl⟩, z, rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
