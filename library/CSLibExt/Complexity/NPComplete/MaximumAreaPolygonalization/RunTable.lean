/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Coverage
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Schedule

/-!
# Routing table of a signed cell

Use a pair of turns to attach each occurrence to its vertical column.
At the row of the disk it either enters directly or turns towards the
disk. Adjacent cells share the binary disks of the seam equalities.
At the two ends of each row of cells one of the two seam cables is
retained and connected to a pin instead.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Tiles Spin Lanes Positions Schedule

/-- Orientation of a switch in the upper or lower row of its variable. -/
def origin (x : Place) : Pose :=
  ⟨((square x).1, (square x).2),
    if x.2.val < (location x.1).2.2 then east else west⟩

/-- Vertical column of an occurrence, position of its disk, and arm
at which it arrives. -/
structure Target where
  col : ℤ
  pose : Pose
  arm : Sink
  deriving DecidableEq

/-- Specify the column, row and column of the disk, rotation and arm. -/
def atDisk (u i j : ℤ) (r : Spin) (a : Sink) : Target := ⟨u, ⟨(i, j), r⟩, a⟩

/-- Disk destinations in occurrence order. The two east and two
south exits end at the initial column or row of the next cell. -/
def targets : List Target :=
  [ atDisk 8 29 8 .west (.three 1), atDisk 4 29 8 .west (.three 0),
    atDisk 12 29 8 .west (.three 2), atDisk 16 48 13 .east (.two 0),
    atDisk 12 48 13 .east (.two 1), atDisk 8 15 9 .east (.two 1),
    atDisk 16 15 9 .east (.two 0), atDisk 24 53 24 .west (.three 1),
    atDisk 20 53 24 .west (.three 0), atDisk 28 53 24 .west (.three 2),
    atDisk 32 72 29 .east (.two 0), atDisk 28 72 29 .east (.two 1),
    atDisk 24 49 25 .east (.two 1), atDisk 32 49 25 .east (.two 0),
    atDisk 20 17 24 .west (.three 0), atDisk 24 17 24 .west (.three 1),
    atDisk 28 17 24 .west (.three 2), atDisk 24 7 25 .east (.two 1),
    atDisk 32 7 25 .east (.two 0), atDisk 32 30 29 .east (.two 0),
    atDisk 28 30 29 .east (.two 1), atDisk 40 50 40 .west (.three 1),
    atDisk 36 50 40 .west (.three 0), atDisk 44 50 40 .west (.three 2),
    atDisk 32 70 33 .east (.two 1), atDisk 36 70 33 .east (.two 0),
    atDisk 40 44 41 .east (.two 1), atDisk 48 44 41 .east (.two 0),
    atDisk 44 28 52 .west (.three 0), atDisk 52 28 52 .west (.three 1),
    atDisk 56 28 52 .west (.three 2), atDisk 48 8 49 .east (.two 1),
    atDisk 60 8 49 .east (.two 0), atDisk 60 47 57 .east (.two 0),
    atDisk 56 47 57 .east (.two 1), atDisk 64 16 68 .west (.three 0),
    atDisk 68 16 68 .west (.three 1), atDisk 72 16 68 .west (.three 2),
    atDisk 68 6 69 .east (.two 1), atDisk 76 6 69 .east (.two 0),
    atDisk 76 27 73 .east (.two 0), atDisk 72 27 73 .east (.two 1),
    atDisk 68 51 68 .west (.three 1), atDisk 64 51 68 .west (.three 0),
    atDisk 72 51 68 .west (.three 2), atDisk 76 69 73 .east (.two 0),
    atDisk 72 69 73 .east (.two 1), atDisk 68 46 69 .east (.two 1),
    atDisk 76 46 69 .east (.two 0), atDisk 80 45 84 .west (.three 0),
    atDisk 84 45 84 .west (.three 1), atDisk 96 45 84 .west (.three 2),
    atDisk 84 43 85 .east (.two 1), atDisk 100 43 85 .east (.two 0),
    atDisk 88 55 89 .east (.two 1), atDisk 92 55 89 .east (.two 0),
    atDisk 24 86 36 .east (.three 2), atDisk 36 86 36 .east (.three 1),
    atDisk 40 86 36 .east (.three 0), atDisk 20 88 21 .east (.two 1),
    atDisk 28 88 21 .east (.two 0), atDisk 44 87 45 .east (.two 1),
    atDisk 48 87 45 .east (.two 0), atDisk 16 92 20 .west (.three 0),
    atDisk 24 92 20 .west (.three 2), atDisk 20 92 20 .west (.three 1),
    atDisk 8 90 9 .east (.two 1), atDisk 12 90 9 .east (.two 0),
    atDisk 24 98 25 .east (.two 1), atDisk 28 98 25 .east (.two 0),
    atDisk 52 91 56 .west (.three 0), atDisk 56 91 56 .west (.three 1),
    atDisk 60 91 56 .west (.three 2), atDisk 56 89 57 .east (.two 1),
    atDisk 64 89 57 .east (.two 0), atDisk 28 97 29 .east (.two 1),
    atDisk 32 97 29 .east (.two 0), atDisk 8 107 32 .east (.three 2),
    atDisk 32 107 32 .east (.three 1), atDisk 36 107 32 .east (.three 0),
    atDisk 4 109 5 .east (.two 1), atDisk 8 109 5 .east (.two 0),
    atDisk 40 108 41 .east (.two 1), atDisk 44 108 41 .east (.two 0),
    atDisk 84 13 88 .east (.three 2), atDisk 88 13 88 .east (.three 1),
    atDisk 92 13 88 .east (.three 0), atDisk 80 14 81 .east (.two 1),
    atDisk 88 14 81 .east (.two 0), atDisk 96 22 97 .east (.two 1),
    atDisk 100 22 97 .east (.two 0), atDisk 108 54 108 .west (.three 1),
    atDisk 104 54 108 .west (.three 0), atDisk 112 54 108 .west (.three 2),
    atDisk 80 71 81 .east (.two 1), atDisk 84 71 81 .east (.two 0),
    atDisk 108 52 109 .east (.two 1), atDisk 116 52 109 .east (.two 0),
    atDisk 88 1 88 .west .pin, atDisk 4 60 0 .east (.two 0),
    atDisk 4 85 0 .east (.two 0), atDisk 120 60 124 .east (.two 1),
    atDisk 80 85 124 .east (.two 1), atDisk 8 0 8 .north (.two 1),
    atDisk 4 0 4 .north (.two 1), atDisk 8 114 8 .north (.two 0),
    atDisk 4 114 4 .north (.two 0) ]

/-- The destination list has length 107. -/
theorem targets_length : targets.length = 107 := by decide +kernel

/-- Convert a shared binary disk to a unit disk at a row endpoint.
The east pin is in the last column of the current cell. -/
def target (westEnd eastEnd : Bool) (i : Fin 107) : Target :=
  if westEnd && i.val == 100 then atDisk 4 85 0 south .pin else
  if eastEnd && i.val == 102 then atDisk 80 85 123 north .pin else
  targets.getD i (atDisk 0 0 0 north .pin)

/-- Quarter-turn from a vertical run to the indicated horizontal direction.
The second result selects the reverse traversal of the turning template. -/
def corner (up right : Bool) : Spin × Bool :=
  if up then (if right then south else west, !right)
  else (if right then east else north, right)

/-- A straight section omitting the two end squares. -/
def between (p : Z) (n : ℕ) (vertical rev : Bool) : List Run :=
  (List.range n).map fun j =>
    let d : ℤ := if rev then (j : ℤ) + 1 else -((j : ℤ) + 1)
    let q := if vertical then (p.1 - d, p.2) else (p.1, p.2 + d)
    ⟨⟨q, if vertical then north else east⟩, .straight, rev⟩

/-- All pass squares from a variable to the chosen disk. -/
def course (o : Pose) (t : Target) : List Run :=
  let up := o.spin == east
  let r := if up then o.addr.1 - 1 else o.addr.1 + 1
  let i := t.pose.addr.1
  let j := t.pose.addr.2
  let a := corner up (decide (o.addr.2 < t.col))
  let right := decide (t.col < j)
  let b := corner up right
  [⟨⟨(r, o.addr.2), a.1⟩, .bend, a.2⟩, ⟨⟨(r, t.col), back west a.1⟩, .bend, !a.2⟩] ++
    between (r, t.col) ((i - r).natAbs - 1) true up ++
    if t.col = j then [] else
      ⟨⟨(i, t.col), b.1⟩, .bend, b.2⟩ :: between (i, t.col) ((j - t.col).natAbs - 1) false right

/-- The outgoing arm for one of the 107 slots, with optional row-end changes. -/
def lane (live neg westEnd eastEnd : Bool) (i : Fin 107) : Cable :=
  let o := origin (seat live neg i)
  let t := target westEnd eastEnd i
  ⟨o, .five 2, course o t, t.pose, t.arm⟩

/-- The cable to a clause within the cell. -/
def body (live neg : Bool) (i : Fin 99) : Cable :=
  lane live neg false false (code (.body i))

/-- The turn permutation advances by one arm at an unchanged disk. -/
theorem body_turn (i : Fin 99) :
    let a := target false false (code (.body i))
    let b := target false false (code (.body (turn i)))
    b.pose = a.pose ∧ b.arm = a.arm.succ := by
  revert i
  decide +kernel

/-- The internal cables fit from the source switch to the clause disk. -/
theorem body_fits (live neg : Bool) (i : Fin 99) :
    let a := body live neg i
    Fits a.fromArm a.toArm a.runs := by
  revert i
  cases live <;> cases neg <;> decide +kernel

/-- The cable of a slot. Boundary slots use only their side, sign,
and the corresponding boundary flag. -/
def border (a : Mode) : Slot → Cable
  | .west t => lane false false a.west false (code (.west t))
  | .east t => lane false false false a.east (code (.east t))
  | .north t => lane false false false false (code (.north t))
  | .south t => lane false false false false (code (.south t))
  | .body i => body (a.pos || a.neg) a.neg i

/-- All slots route from the prescribed switch position. -/
theorem starts (a : Mode) (l : Slot) :
    (border a l).start = origin (seat (a.pos || a.neg) a.neg (code l)) ∧
      (border a l).src = .five 2 := by
  cases l with
  | body i => exact ⟨rfl, rfl⟩
  | west t | east t | north t | south t =>
    cases t <;> cases hp : a.pos <;> cases hn : a.neg <;> exact ⟨rfl, rfl⟩

/-- All slots route to the specified target, including both pins. -/
theorem finishes (a : Mode) (l : Slot) :
    let b := target a.west a.east (code l)
    (border a l).stop = b.pose ∧ (border a l).dst = b.arm := by
  have hi (i : Fin 99) : target a.west a.east (code (.body i)) =
      target false false (code (.body i)) := by
    simp [target, Schedule.code, show i.val ≠ 100 by omega, show i.val ≠ 102 by omega]
  cases l with
  | body i => rw [hi]; exact ⟨rfl, rfl⟩
  | west t | east t | north t | south t =>
    rcases a with ⟨_, _, w, e, _, _⟩
    cases t <;> cases w <;> cases e <;> exact ⟨rfl,rfl⟩

/-- All slots, including the modified row endpoints, have matching sockets. -/
theorem fit (a : Mode) (l : Slot) :
    let b := border a l
    Lanes.Fits b.fromArm b.toArm b.runs := by
  cases l with
  | body i => exact body_fits _ _ i
  | west t => simp only [border]; cases a.west <;> cases t <;> decide +kernel
  | east t => simp only [border]; cases a.east <;> cases t <;> decide +kernel
  | north t | south t => simp only [border]; cases t <;> decide +kernel

/-- Next position on the variable cycle. -/
def forward (x : Place) : Place := ⟨x.1, finRotate _ x.2⟩

/-- The position whose outgoing arms face the current incoming arms. -/
def previous (x : Place) : Place := ⟨x.1, (finRotate _).symm x.2⟩

/-- The binary arm indices are inner outgoing, outer outgoing,
outer incoming and inner incoming, in this order. -/
def branch (live : Bool) (i : Fin 4) : Source :=
  if live then .five (if i.val < 2 then i.castSucc else i.succ) else .four i

/-- The double disk is one step ahead of the outgoing switch,
with the same rotation. -/
def diskPose (o : Pose) : Pose := ⟨o.addr + hop o.spin, o.spin⟩

/-- The three passages of a return at the end of a variable row.
Coordinates are given relative to the outgoing switch. -/
def loops (o : Pose) (high : Bool) : List Run :=
  let d : ℤ := if o.spin == east then 1 else -1
  let p := fun i j r => (⟨o.addr + (d * i, d * j), r⟩ : Pose)
  [⟨p 1 1 o.spin, .across high, true⟩,
   ⟨p 1 2 (facing o.spin north), .elbow high, true⟩,
   ⟨p 0 2 (facing o.spin west), .elbow high, true⟩]

/-- A binary cable. Only the incoming arms at the ends of the rows
use intermediate passages. -/
def binary (x : Place) (live : Bool) (i : Fin 4) : Cable :=
  let a := origin x
  let b := if i.val < 2 then a else origin (previous x)
  let rs := if a.spin = b.spin then [] else loops b (i == 3)
  ⟨a, branch live i, rs, diskPose b, .double (3 - i)⟩

/-- Every binary cable has matching sockets. -/
theorem binary_fit (x : Place) (live : Bool) (i : Fin 4) :
    let a := binary x live i
    Lanes.Fits a.fromArm a.toArm a.runs := by
  rcases x with ⟨v,j⟩
  revert i live j
  cases v <;> decide +kernel

/-- For outgoing indices zero and one, the facing cable at the next
switch reaches the same disk pose at the successor arm. -/
theorem binary_pair (x : Place) (a b : Bool) (i : Fin 4) (hi : i.val < 2) :
    let u := binary x a i
    let v := binary (forward x) b (3 - i)
    v.stop = u.stop ∧ v.dst = u.dst.succ := by
  have h : previous (forward x) = x := by
    exact congrArg (Sigma.mk x.1) ((finRotate (size x.1)).symm_apply_apply x.2)
  have h' : ∀ t : Fin 4, t.val < 2 → ¬(3 - t : Fin 4).val < 2 := by decide
  simp [binary, hi, h' i hi, h, Sink.succ]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
