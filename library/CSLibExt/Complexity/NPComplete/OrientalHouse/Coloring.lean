/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Transfer
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Layout

/-!
# Identifying the Boolean signals of a drawn layer

Within a layer, name each input by its lane number. Reserve the remaining
four names for the lower fork, two horizontal connections and free input
of a NAND. Assign a signed name at each end of every run. The signs agree
across the junctions that just carry a signal. Along a run a change of
sign specifies a negative wire. No name depends on a choice of values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-- Name of a signal and whether to complement it. -/
abbrev Literal := ℕ × Bool

/-- A labeled logical run with two signed ends. -/
structure Cable where
  edge : Tile.Run
  src : Literal
  dst : Literal

/-- The two endpoints of a run as position, neighbor and literal. -/
def Cable.ends (c : Cable) : List (Point × Point × Literal) :=
  [(c.edge.a, c.edge.b, c.src), (c.edge.b, c.edge.a, c.dst)]

/-- Valuation at an endpoint. -/
def value (v : ℕ → Bool) (x : Literal) : Bool := v x.1 ^^ x.2

/-- Assign the same literal at both ends of each run. -/
def constant (l : Literal) (rs : List Tile.Run) : List Cable :=
  rs.map fun r => ⟨r, l, l⟩

/-- A ternary layer uses negative inputs, positive internal arms and a
negative output. Each complemented input is inverted on the last step
before the constraint, and the output on the first step from the fork. -/
def tripleCable (k j : ℕ) : List Cable :=
  (triple j).zipIdx.map fun z =>
    let r := z.1
    let h := z.2
    if h < 6 then ⟨r, (if h < 3 then j else j + 1, false),
      (if h < 3 then j else j + 1, decide (h = 2 ∨ h = 5))⟩
    else if h = 6 then ⟨r, (k + 3, false), (k + 3, false)⟩
    else if h = 7 then ⟨r, (k + 1, false), (k + 1, false)⟩
    else if h = 8 then ⟨r, (k + 2, false), (k + 2, false)⟩
    else ⟨r, (k, decide (15 < h)), (k, decide (15 ≤ h))⟩

/-- Labeled version of the drawing of a single layer. -/
def cables (k : ℕ) : Option Logic.Op → List Cable
  | none => (List.range k).flatMap fun i => constant (i, false) (carry i i 0)
  | some (.dup j) => (List.range k).flatMap fun i => constant (i, false)
      (if i = j then fork j else if i < j then carry i i 0
        else carry i (i + 1) (20 - 2 * (i : ℤ)))
  | some (.nand j) => (List.range k).flatMap fun i =>
      if i = j then tripleCable k j else constant (i, false)
        (if i = j + 1 then [] else if i < j then carry i i 0
          else carry i (i - 1) (16 + 2 * (i : ℤ)))

/-- Literal at each bottom lead in order. -/
def outputs (k : ℕ) (op : Option Logic.Op) : List Literal :=
  let input := (List.range k).map fun i => (i, false)
  match op with
  | none => input
  | some (.dup j) => input.take j ++ (j, false) :: input.drop j
  | some (.nand j) => input.take j ++ (k, true) :: input.drop (j + 2)

/-- Three sets of literals at the constraints, in the order of the equations. -/
def equations (k : ℕ) : Option Logic.Op → List (Point × List Literal)
  | some (.nand j) => [((lane j + 10, 8), [(j, true), (k, false), (k + 1, false)]),
      ((lane j + 12, 8), [(k + 3, false), (k + 1, false), (k + 2, false)]),
      ((lane j + 14, 8), [(j + 1, true), (k + 2, false), (k, false)])]
  | _ => []

/-- The incidences of a particular junction. -/
def touches (cs : List Cable) (p : Point) : List Literal :=
  ((cs.flatMap Cable.ends).filter fun t => t.1 == p).map fun t => t.2.2

/-- Validate the three kinds of interface with the drawn runs: each gate
has exactly the indicated three literals, all other junctions carry a common
signed value, and the two rims expose the indicated inputs and outputs. -/
def labeled (k : ℕ) (op : Option Logic.Op) : Bool :=
  let cs := cables k op
  let eqs := equations k op
  let marks := eqs.map Prod.fst
  let allEnds := cs.flatMap Cable.ends
  (eqs.all fun e =>
    let ts := touches cs e.1
    ts.length == 3 && e.2.all (fun t => ts.contains t)) &&
  (allEnds.all fun e => marks.contains e.1 ||
    ((touches cs e.1).length ≤ 3 && (touches cs e.1).all (· == e.2.2))) &&
  ((List.range k).all fun j => touches cs (lane j, 0) == [(j, false)]) &&
  ((outputs k op).zipIdx.all fun z => touches cs (lane z.2, 32) == [z.1])

/-- The decorated lists use precisely the geometric runs checked for separation. -/
theorem underlying (k : ℕ) (op : Option Logic.Op) : (cables k op).map Cable.edge = layer k op := by
  have erase (l rs) : (constant l rs).map Cable.edge = rs := by
    simp [constant, Function.comp_def]
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · simp only [cables, layer, List.map_flatMap, erase]
  · simp only [cables, layer, List.map_flatMap, erase]
  · rw [cables, layer, List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, erase, ite_eq_right h]

/-- Every legal instruction layer has the stated endpoint labels. -/
theorem labeled_ok {k : ℕ} {op : Option Logic.Op} (h : legal k op) : labeled k op := by
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have ok : ∀ a : Fin 6, legal a.val none → labeled a.val none := by decide +kernel
    exact ok ⟨k, by simp [legal] at h; omega⟩ h
  · have ok : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        labeled a.val (some (.dup b.val)) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have ok : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        labeled a.val (some (.nand b.val)) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
