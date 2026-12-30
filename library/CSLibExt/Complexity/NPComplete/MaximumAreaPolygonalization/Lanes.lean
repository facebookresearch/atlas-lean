/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Routing

/-!
# Local descriptions of the six tracks

Number each track from the point of view of the source switch, so
that the order is reversed on entering a disk. A switch sector starts
at track 2 of the current arm and ends at track 1 of the next arm.
The corresponding quadrilateral at the other end starts at track 1
and ends at track 4 of the next arm around the disk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Tiles Spin

/-- An end of a bundle at the indicated side of a square. The offset
increases in counterclockwise order. -/
structure Mouth where
  side : Spin
  offset : ℤ
  deriving DecidableEq

/-- Signed displacement of track `i` from the center of the bundle. -/
def pitch (i : Fin 6) : ℤ := 1000 * (i.val : ℤ) - 2500

/-- A track leaving the square. -/
def Mouth.send (a : Mouth) (i : Fin 6) := rot a.side (10000, a.offset + pitch i)

/-- A track entering the square. -/
def Mouth.take (a : Mouth) (i : Fin 6) := rot a.side (10000, a.offset - pitch i)

/-- A switch arm in one of the two switch templates. -/
inductive Source
  | four (i : Fin 4)
  | five (i : Fin 5)
  deriving DecidableEq

/-- A disk arm. The double disk has two separate binary disks, one
in each horizontal lane. -/
inductive Sink
  | pin
  | two (i : Fin 2)
  | three (i : Fin 3)
  | double (i : Fin 4)
  deriving DecidableEq

/-- A passage through a straight or turning piece. A double passage
uses one of the lanes at offsets ±5000. -/
inductive Pass
  | straight
  | bend
  | across (high : Bool)
  | elbow (high : Bool)
  deriving DecidableEq

/-- The four horizontal mouths in cyclic order, starting at the
lower one on the right. -/
def horizontal (i : ℕ) : Mouth :=
  match i with
  | 0 => ⟨east, -5000⟩
  | 1 => ⟨east, 5000⟩
  | 2 => ⟨west, -5000⟩
  | _ => ⟨west, 5000⟩

/-- Read vertex `j` cyclically on template polygon `p`, defaulting
to the origin if the polygon or vertex is missing. -/
def cornerAt (g : Shape) (p j : ℕ) : Z :=
  let l := (piece g).polygons.getD p []
  (l.getD (j % l.length) []).headD (0, 0)

/-- Intermediate vertices on the loose path, excluding its two ends. -/
def inside (g : Shape) (k : ℕ) := ((piece g).loose.getD k []).tail.dropLast

/-- Ordered quadruple of vertices. -/
def quartet (f : Fin 4 → Z) := [f 0, f 1, f 2, f 3]

/-- Read six tracks in order. -/
def six (f : Fin 6 → List Z) := f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5

namespace Source

/-- Switch template of a source arm. -/
def shape : Source → Shape
  | four _ => .s4
  | five _ => .s5

/-- Index of the arm in switch order. -/
def num : Source → ℕ
  | four i => i
  | five i => i

/-- Next arm in counterclockwise order. -/
def succ : Source → Source
  | four i => four (i + 1)
  | five i => five (i + 1)

/-- Exit of this arm. -/
def mouth : Source → Mouth
  | four i => horizontal i
  | five i => if i.val = 2 then ⟨north, 0⟩ else horizontal (if i.val < 2 then i else i.val - 1)

/-- Sector vertices, beginning at the first vertex of the principal contact. -/
def sw (a : Source) (j : Fin 4) : Z := cornerAt a.shape 0 (4 * a.num + 1 + j.val)

/-- Bend between this arm and the following arm. -/
def around (a : Source) := inside a.shape a.num

/-- Coordinates assigned to this arm, including its boundary points. -/
def pile (a : Source) :=
  quartet a.sw ++ a.around ++ six fun i => [a.mouth.send i]

end Source

namespace Sink

/-- Disk template of a target arm. -/
def shape : Sink → Shape
  | pin => .d1
  | two _ => .d2
  | three _ => .d3
  | double _ => .twin

/-- Next arm at the same disk. -/
def succ : Sink → Sink
  | pin => pin
  | two i => two (i + 1)
  | three i => three (i + 1)
  | double i => double (3 - i)

/-- Entry of this arm. -/
def mouth : Sink → Mouth
  | pin => ⟨north, 0⟩
  | two i => ⟨if i.val = 0 then east else west, 0⟩
  | three i => ⟨if i.val = 0 then east else if i.val = 1 then north else west, 0⟩
  | double i => horizontal i

/-- Quadrilateral and loose-path index after a disk arm. -/
def num : Sink → ℕ
  | pin => 0
  | two i => i
  | three i => i
  | double i => if i.val < 2 then i else 5 - i.val

/-- Vertex `j` of the optional quadrilateral after an arm at its disk. -/
def join (a : Sink) (j : Fin 4) : Z :=
  let shift := match a with
    | pin => 2
    | three i => if i.val < 2 then 1 else 0
    | _ => 0
  cornerAt a.shape a.num (shift + j.val)

/-- Additional leads between the boundary of a pin and its corners,
in order from the boundary toward the polygon. -/
def extra : Sink → Fin 6 → List Z
  | pin, i => match i.val with
    | 0 => [(-2500, -1000)]
    | 1 => [(-1500, 1000)]
    | 4 => [(1500, 1000)]
    | 5 => [(2500, -1000), (1500, -1000)]
    | _ => []
  | _, _ => []

/-- Interior of the path from track 2 to track 3 of the next arm. -/
def around (a : Sink) : List Z :=
  let l := inside a.shape a.num
  if a = pin then l.reverse else l

/-- Coordinates assigned to a disk arm, including its boundary points. -/
def pile (a : Sink) :=
  quartet a.join ++ a.around ++ six fun i => a.mouth.take i :: a.extra i

end Sink

namespace Pass

/-- Template for a straight or turning passage. -/
def shape : Pass → Shape
  | straight => .bar
  | bend => .turn
  | across _ => .parallel
  | elbow _ => .elbow

/-- Offset of the passage at its eastern end. -/
def offset : Pass → ℤ
  | straight | bend => 0
  | across h | elbow h => if h then 5000 else -5000

/-- Eastern mouth of the passage. -/
def right (a : Pass) : Mouth := ⟨east, a.offset⟩

/-- Other mouth of the passage. -/
def left (a : Pass) : Mouth :=
  ⟨match a with | straight | across _ => west | _ => north, -a.offset⟩

/-- Intermediate vertex on each track, read from the eastern mouth. -/
def via (a : Pass) (i : Fin 6) : Z :=
  let y := a.offset - pitch i
  match a with
  | straight | across _ => (0, y)
  | _ => (y, y)

/-- Coordinates on this passage, including both ends of each track. -/
def pile (a : Pass) := six fun i => [a.right.take i, a.via i, a.left.send i]

end Pass

/-- Either direction of a segment of a template. -/
def segmentIn (g : Shape) (x y : Z) : Prop :=
  (x, y) ∈ arcs (piece g) ∨ (y, x) ∈ arcs (piece g)

/-- For a shape `g`, decide whether either orientation of the segment between two points appears
in the arc list of `piece g`. -/
instance instDecidableSegmentIn (g : Shape) : DecidableRel (segmentIn g) :=
  fun _ _ => by unfold segmentIn; infer_instance

/-- The two optional directions form a positive angle, and the wire
lies strictly outside it. Arguments are the vertex, next and previous
vertices of its polygon, and the adjacent wire point. -/
def outward (x a c r : Z) : Prop := 0 < tri x a c ∧ (tri x a r < 0 ∨ tri x r c < 0)

private instance instDecidableOutward (x a c r : Z) : Decidable (outward x a c r) := by
  unfold outward
  infer_instance

/-- Predecessor of an arm in its switch. -/
def Source.prev : Source → Source
  | .four i => .four (i - 1)
  | .five i => .five (i - 1)

/-- Switch-side connections and exterior angles of one sector. -/
def Source.Test (a : Source) : Prop :=
  let x := a.sw
  let f := a.mouth.send
  let q := a.succ.mouth.send
  let r := segmentIn a.shape
  a.succ.prev = a ∧ a.prev.succ = a ∧
  r (x 0) (f 2) ∧ r (x 1) (f 3) ∧ r (x 2) (f 4) ∧ r (x 3) (q 1) ∧
  (f 5 :: (a.around ++ [q 0])).IsChain r ∧
  r (x 0) (x 1) ∧ r (x 1) (x 2) ∧ r (x 2) (x 3) ∧ r (x 3) (a.succ.sw 0) ∧
  outward (x 0) (x 1) (a.prev.sw 3) (f 2) ∧ outward (x 1) (x 2) (x 0) (f 3) ∧
  outward (x 2) (x 3) (x 1) (f 4) ∧ outward (x 3) (a.succ.sw 0) (x 2) (q 1)

private instance instDecidableSourceTest (a : Source) : Decidable a.Test := by
  unfold Source.Test
  dsimp only
  infer_instance

/-- Each of the nine switch arms has the specified leads, connecting
path, and polygon edges and passes the four outward tests. -/
theorem Source.test (a : Source) : a.Test := by
  cases a with
  | four i => revert i; decide +kernel
  | five i => revert i; decide +kernel

/-- An incoming track's boundary point and its extra lead points. -/
def Sink.lead (a : Sink) (i : Fin 6) := a.mouth.take i :: a.extra i

/-- The last vertex before reaching the corner. -/
def Sink.tip (a : Sink) (i : Fin 6) := (a.lead i).getLastD (0, 0)

/-- Disk-side connections and exterior angles of one optional switch. -/
def Sink.Test (a : Sink) : Prop :=
  let x := a.join
  let b := a.succ
  let r := segmentIn a.shape
  (a.lead 1 ++ [x 0]).IsChain r ∧ (a.lead 0 ++ [x 1]).IsChain r ∧
  (b.lead 5 ++ [x 2]).IsChain r ∧ (b.lead 4 ++ [x 3]).IsChain r ∧
  a.extra 2 = [] ∧ a.extra 3 = [] ∧
  (a.mouth.take 2 :: (a.around ++ [b.mouth.take 3])).IsChain r ∧
  r (x 0) (x 1) ∧ r (x 1) (x 2) ∧ r (x 2) (x 3) ∧ r (x 3) (x 0) ∧
  outward (x 0) (x 1) (x 3) (a.tip 1) ∧ outward (x 1) (x 2) (x 0) (a.tip 0) ∧
  outward (x 2) (x 3) (x 1) (b.tip 5) ∧ outward (x 3) (x 0) (x 2) (b.tip 4)

private instance instDecidableSinkTest (a : Sink) : Decidable a.Test := by
  unfold Sink.Test
  dsimp only
  infer_instance

/-- Each disk arm has the four leads, central path, and quadrilateral
edges specified above and passes the outward tests. -/
theorem Sink.test (a : Sink) : a.Test := by
  cases a with
  | pin => decide +kernel
  | two i | three i | double i => revert i; decide +kernel

/-- Both segments of every passage run along arcs of its template. -/
theorem Pass.test (a : Pass) (i : Fin 6) :
    segmentIn a.shape (a.right.take i) (a.via i) ∧
      segmentIn a.shape (a.via i) (a.left.send i) := by
  revert i
  cases a with
  | straight | bend => decide +kernel
  | across h | elbow h => cases h <;> decide +kernel

/-- One share of a square, identified by an arm or passage. -/
inductive Share
  | first (a : Source)
  | last (a : Sink)
  | pass (a : Pass)
  deriving DecidableEq

namespace Share

/-- Template used by the share. -/
def shape : Share → Shape
  | first a => a.shape
  | last a => a.shape
  | pass a => a.shape

/-- Unrotated points of a share before distributing boundary joints. -/
def pile : Share → List Z
  | first a => a.pile
  | last a => a.pile
  | pass a => a.pile

/-- Positions belonging to the open square. -/
def core : Share → List Z
  | first a => quartet a.sw ++ a.around
  | last a => quartet a.join ++ a.around ++ six a.extra
  | pass a => six fun i => [a.via i]

/-- All shares in the template, with no repetition. -/
def all : Shape → List Share
  | .s4 => (List.finRange 4).map fun i => first (.four i)
  | .s5 => (List.finRange 5).map fun i => first (.five i)
  | .d1 => [last .pin]
  | .d2 => (List.finRange 2).map fun i => last (.two i)
  | .d3 => (List.finRange 3).map fun i => last (.three i)
  | .twin => (List.finRange 4).map fun i => last (.double i)
  | .turn => [pass .bend]
  | .bar => [pass .straight]
  | .parallel => [pass (.across false), pass (.across true)]
  | .elbow => [pass (.elbow false), pass (.elbow true)]
  | .blank => []

/-- A share belongs to the list for its template. -/
theorem mem (a : Share) : a ∈ all a.shape := by
  rcases a with (i | i | i)
  · cases i <;> simp [shape, Source.shape, all]
  · cases i <;> simp [shape, Sink.shape, all]
  · cases i <;> simp [shape, Pass.shape, all]

/-- All points and the specified interior positions satisfy their
respective bounds. The point lists are jointly free of repetitions. -/
theorem bounds (g : Shape) :
    ((all g).flatMap pile).Nodup ∧
    (∀ p ∈ (all g).flatMap pile, |p.1| ≤ 10000 ∧ |p.2| ≤ 10000) ∧
    (∀ p ∈ (all g).flatMap core, |p.1| < 10000 ∧ |p.2| < 10000) := by
  cases g <;> decide +kernel

/-- There is no repeated position within a share. -/
theorem nodup (a : Share) : a.pile.Nodup :=
  (List.nodup_flatMap.mp (bounds a.shape).1).1 _ a.mem

/-- Two shares of the same template containing a common point are equal. -/
theorem unique {a b : Share} (he : a.shape = b.shape) {z : Z}
    (ha : z ∈ a.pile) (hb : z ∈ b.pile) : a = b := by
  have h := (List.nodup_flatMap.mp (bounds a.shape).1).2
  by_contra hn
  let : Std.Symm (Function.onFun List.Disjoint pile) :=
    ⟨fun _ _ h' => List.disjoint_symm h'⟩
  exact h.forall a.mem
    (show b ∈ all a.shape by rw [he]; exact b.mem) hn ha hb

end Share

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
