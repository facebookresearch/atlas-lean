/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Frames

/-!
# Names of the exterior contacts

Index each contact by its arm and track. The two ends of a link use
opposite signs for the clockwise offset. At a signal, the east track
comes from the last slot of the preceding gap. Check the resulting
successors against the lists used to trace the four canonical shapes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.PortTags

open Tile Net Track ExteriorTransfer

abbrev Idx (m : Shape) := Fin (centers m).length

def coord : Fin 5 → ℤ := ![-20, -8, 0, 8, 20]

/-- The contact immediately north of the switch outlet of this track. -/
def mouth (m : Shape) (i : Idx m) (t : Track) : Point :=
  let aux (j : Idx m) (b : Bool) (x : ℤ) := (wheelAt m (some (j, b))).origin + (x, -30)
  match t with
  | right => mainPort m i 0
  | Track.center => mainPort m i 1
  | left => mainPort m i 2
  | dummy => mainPort m i 3
  | west => aux i false (-5)
  | before => aux i false 7
  | after => aux i true (-5)
  | east => aux ((finRotate _).symm i) true 7

abbrev Sig (m : Shape) := Idx m × (Track ⊕ Fin 5)

def signalPoint (m : Shape) : Sig m → Point
  | (i, .inl t) => mouth m i t
  | (i, .inr k) => terminal (centers m)[i] (-coord k)

def signalNext (m : Shape) : Sig m → Sig m
  | (i, .inr k) => (i, .inl (PortWalk.track k))
  | (i, .inl t) => (i, match PortWalk.lane t with
    | none => .inl (if t = dummy then before else if t = before then after else dummy)
    | some k => .inr k)

abbrev Gate (m : Shape) := Idx m × Fin 5

def gatePoint (m : Shape) (j : Gate m) := terminal (centers m)[j.1] (coord j.2)

/-- On a unary gate the left and right sectors are separate. -/
def gateNext (m : Shape) (j : Gate m) : Gate m :=
  let i := j.1
  let r := finRotate _ i
  ![(i, 1), if r = i then (i, 0) else ((finRotate _).symm i, 3), (r, 2), (i, 4),
    if r = i then (i, 3) else (r, 0)] j.2

def straightPoint (d : Fin 4) (j : Bool × Fin 5) :=
  rimBlock (if j.1 then d + 2 else d) (if j.1 then coord j.2 else -coord j.2)

/-- Labels name every stop exactly once and give the recorded next stop. -/
def Table {T : Type} (pairs : List (Point × Point)) (p : T → Point) (step : T → T) :=
  (∀ i j, p i = p j → i = j) ∧ (∀ x ∈ pairs.map Prod.fst, ∃ i, p i = x) ∧
    ∀ i, (p i, p (step i)) ∈ pairs

theorem signalTable (m) : Table (signalPairs m) (signalPoint m) (signalNext m) := by
  refine ⟨?_, ?_, ?_⟩ <;> cases m <;> decide +kernel

theorem gateTable (m) : Table (gatePairs m) (gatePoint m) (gateNext m) := by
  unfold Table
  cases m <;> decide +kernel

theorem straightTable (d : Fin 4) (h : d = 0 ∨ d = 2) :
    Table (pairs .straight none) (straightPoint d) (fun j => (!j.1, j.2)) := by
  unfold Table
  rcases h with rfl | rfl <;> decide +kernel

theorem inside (m i t) : portSide (mouth m i t) = 2 := by
  cases m <;> revert i t <;> decide +kernel

theorem rim (d k) (b : Bool) :
    portSide (rimBlock d (if b then coord k else -coord k)) = d := by
  revert d k b
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.PortTags
