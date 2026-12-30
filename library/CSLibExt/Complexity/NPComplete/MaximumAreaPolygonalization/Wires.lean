/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Incidence
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
import Mathlib.Data.Fintype.Sigma

/-!
# From bundles to compulsory wires

Number the six tracks at each switch arm in counterclockwise order.
At the opposite end of a bundle their order reverses. Tracks 2 and 3
connect the principal contacts via the disk. For the private disk
rotation from leaf to incoming (`g.rev e = true`), tracks 4 and 1
connect the leaf to the optional switches. Tracks 5 and 0 then join
two optional switches through the corner between successive arms.

Use a separate list of intermediate vertices for each compulsory
wire. Numbering from zero along that list with both endpoints included
gives the underlying vertex type. In particular, subdividing different
wires into different numbers of pieces does not affect the permutation
test.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

open Equiv Switch Layout

variable {X : Type} {τ : Perm X}

/-- Two endpoints for each contact and the list of internal vertices
from the first endpoint to the second endpoint of its disk successor. -/
structure Paths (τ : Perm X) where
  first : X → Z
  second : X → Z
  mid : X → List Z

namespace Paths

variable (p : Paths τ)

/-- Vertices indexed by their wire and their position on it. -/
abbrev Vertex := Σ x : X, Fin ((p.mid x).length + 2)

/-- First vertex on wire `x`. -/
def start (x : X) : p.Vertex := ⟨x, 0⟩

/-- Last vertex on wire `x`. -/
def stop (x : X) : p.Vertex := ⟨x, Fin.last _⟩

/-- The coordinate word of a wire, including its endpoints. -/
def word (x : X) := p.first x :: (p.mid x ++ [p.second (τ x)])

/-- The coordinate of a vertex. -/
def atVertex (v : p.Vertex) : Z := (p.word v.1)[v.2.val]'(by
  simp [word, Nat.add_assoc])

/-- Advance by one except at the last vertex, where the value stays fixed. -/
def advance (v : p.Vertex) : p.Vertex :=
  ⟨v.1, ⟨min (v.2.val + 1) ((p.mid v.1).length + 1), by omega⟩⟩

private theorem after_first (v : p.Vertex) : v ∉ Set.range p.start ↔ 0 < v.2.val := by
  obtain ⟨x, j⟩ := v
  constructor
  · intro h
    by_contra! hj
    change j.val ≤ 0 at hj
    exact h ⟨x, by rw [show j = 0 from Fin.ext (Nat.eq_zero_of_le_zero hj)]; rfl⟩
  · rintro h ⟨y, e⟩
    have eq := congrArg (fun w : p.Vertex => w.2.val) e
    change 0 = j.val at eq
    exact h.ne eq

private theorem before_stop (v : p.Vertex) :
    v ∉ Set.range (fun i => p.stop (τ.symm i)) ↔ v.2.val < (p.mid v.1).length + 1 := by
  obtain ⟨x, j⟩ := v
  change _ ↔ j.val < (p.mid x).length + 1
  constructor
  · intro h
    by_contra! hj
    refine h ⟨τ x, ?_⟩
    dsimp only
    rw [symm_apply_apply, show j = Fin.last _ from Fin.ext (by simp; omega)]
    rfl
  · rintro h ⟨y, e⟩
    have eq := congrArg Sigma.fst e
    change τ.symm y = x at eq
    dsimp only at e
    rw [eq] at e
    have eq' := congrArg (fun u : p.Vertex => u.2.val) e
    simp [stop] at eq'
    omega

private theorem pred (v : p.Vertex) (hv : v ∉ Set.range p.start) :
    ∃! y : p.Vertex, y ∉ Set.range (fun i => p.stop (τ.symm i)) ∧ p.advance y = v := by
  replace hv := (p.after_first v).mp hv
  obtain ⟨x, j⟩ := v
  change 0 < j.val at hv
  refine ⟨⟨x, ⟨j.val - 1, by omega⟩⟩, ⟨(p.before_stop _).mpr (by dsimp; omega), ?_⟩, ?_⟩
  · exact congrArg (Sigma.mk x) (Fin.ext (by simp; omega))
  · rintro ⟨y, i⟩ ⟨hi, he⟩
    have eq := congrArg Sigma.fst he
    change y = x at eq
    subst y
    replace hi := (p.before_stop _).mp hi
    have he' := congrArg (fun u : p.Vertex => u.2.val) he
    simp only [advance] at he' hi
    exact congrArg (Sigma.mk x) (Fin.ext (by dsimp; omega))

/-- Every path has an internal vertex and the cut is strictly between
the two endpoints of its path. -/
structure OpenAt (v : p.Vertex) : Prop where
  subdivided : ∀ x, p.mid x ≠ []
  left : 0 < v.2.val
  right : v.2.val < (p.mid v.1).length + 1

/-- Opening the indicated path after the cut vertex gives the wiring
whose destination of wire `x` is contact `τ x`. -/
def wiring (v : p.Vertex) (h : p.OpenAt v) : Medial.Wiring p.Vertex τ where
  first := p.start
  second i := p.stop (τ.symm i)
  dst w := τ w.1
  next := p.advance
  rank w := (p.mid w.1).length + 1 - w.2.val
  cut := v
  start _ := rfl
  finish i := apply_symm_apply τ i
  disjoint i j he := by
    have he' := congrArg (fun w : p.Vertex => w.2.val) he
    simp [start, stop] at he'
  step _ _ := rfl
  decrease x hx := by
    replace hx := (p.before_stop _).mp hx
    dsimp [advance]
    omega
  internal x _ := by exact (p.after_first _).mpr (by simp [advance])
  pred := by exact p.pred
  bend i := by
    apply (p.before_stop _).mpr
    simpa [advance, start, List.length_pos_iff] using h.subdivided i
  cutStart := by exact (p.after_first _).mpr h.left
  cutEnd := by exact (p.before_stop _).mpr h.right

/-- The first endpoint of a wire is the first vertex of the contact. -/
theorem start_coord (x : X) : p.atVertex (p.start x) = p.first x := rfl

/-- The last endpoint of a wire is the second vertex of the disk successor. -/
theorem stop_coord (x : X) : p.atVertex (p.stop x) = p.second (τ x) := by
  simp [atVertex, stop, word]

end Paths

open Kind

/-- Six boundary-to-boundary lists per incidence in switch-to-disk
order, extended at the disk end by any intermediate lead vertices.
The two corner lists omit their endpoints on the tracks. The maps
`sw` and `join` give the four switch vertices per incidence and the
four vertices of the optional quadrilateral after that incidence at
the disk, in polygon order. -/
structure Bundles (E : Type) where
  sw : E → Fin 4 → Z
  join : E → Fin 4 → Z
  rail : E → Fin 6 → List Z
  aroundSwitch : E → List Z
  aroundDisk : E → List Z

namespace Bundles

variable {E : Type} (d : Bundles E) (g : Diagram E)

/-- First polygon vertex of each contact. -/
def front : Contact E → Z
  | (main, e) => d.sw e 0
  | (leaf, e) => d.sw e 2
  | (outgoing, e) => d.join (g.s e) 0
  | (incoming, e) => d.join (g.t.symm e) 2

/-- Second polygon vertex of each contact. -/
def rear : Contact E → Z
  | (main, e) => d.sw e 1
  | (leaf, e) => d.sw e 3
  | (outgoing, e) => d.join (g.s e) 1
  | (incoming, e) => d.join (g.t.symm e) 3

/-- Lists of intermediate vertices obtained by splicing at the disk
between tracks 2 and 3, and at the switch between tracks 5 and 0.
The remaining two tracks directly connect switch polygons. -/
def cables : Contact E → List Z
  | (main, e) => d.rail e 2 ++ d.aroundDisk e ++ (d.rail (g.t e) 3).reverse
  | (leaf, e) => d.rail e 4
  | (outgoing, e) => (d.rail (g.s e) 1).reverse
  | (incoming, e) => (d.rail e 5).reverse ++ d.aroundSwitch e ++ d.rail (g.s e) 0

/-- The path data indexed by the contacts of a diagram. -/
def paths : Paths g.disk where
  first := d.front g
  second := d.rear g
  mid := d.cables g

/-- Nonempty tracks ensure the subdivision condition at every contact. -/
theorem subdivided (h : ∀ e i, d.rail e i ≠ []) (x : Contact E) :
    (d.paths g).mid x ≠ [] := by
  obtain ⟨k, e⟩ := x
  cases k <;> simp [paths, cables, h]

/-- The four vertices of an original switch sector, in cyclic order. -/
def sector (e : E) : List Z := [d.sw e 0, d.sw e 1, d.sw e 2, d.sw e 3]

/-- The optional switch at the disk step after `e`. -/
def quad (e : E) : List Z := [d.join e 0, d.join e 1, d.join e 2, d.join e 3]

/-- The four vertices of the quadrilateral after the next arm are the
endpoints of the outgoing contact and the corresponding incoming one. -/
theorem quad_eq (e : E) :
    d.quad (g.s e) = [d.front g (outgoing, e), d.rear g (outgoing, e),
      d.front g (incoming, g.face e), d.rear g (incoming, g.face e)] := by
  simp [quad, front, rear, Diagram.face]

/-- The central path runs through the disk from one sector to the next. -/
theorem main_word (e : E) :
    (d.paths g).word (main, e) =
      d.sw e 0 :: ((d.rail e 2 ++ d.aroundDisk e ++ (d.rail (g.t e) 3).reverse) ++
        [d.sw (g.t e) 1]) := rfl

/-- For the private disk rotation from leaf to incoming, track 4 leads
to the last vertex of the preceding optional quadrilateral. -/
theorem leaf_word (e : E) (h : g.rev e = true) :
    (d.paths g).word (leaf, e) =
      d.sw e 2 :: (d.rail e 4 ++ [d.join (g.t.symm e) 3]) := by
  simp [Paths.word, paths, cables, front, rear, Diagram.disk, Diagram.rotateDisk, h]

/-- With the same rotation, the wire between optional quadrilaterals
goes around the corner at the original switch. -/
theorem incoming_word (e : E) (h : g.rev e = true) :
    (d.paths g).word (incoming, e) =
      d.join (g.t.symm e) 2 ::
        (((d.rail e 5).reverse ++ d.aroundSwitch e ++ d.rail (g.s e) 0) ++
          [d.join (g.s e) 1]) := by
  simp [Paths.word, paths, cables, front, rear, Diagram.disk, Diagram.rotateDisk, h]

/-- With this rotation, track 1 of the next arm runs back to the
fourth vertex of the current sector. -/
theorem outgoing_word (e : E) (h : g.rev e = true) :
    (d.paths g).word (outgoing, e) =
      d.join (g.s e) 0 :: ((d.rail (g.s e) 1).reverse ++ [d.sw e 3]) := by
  simp [Paths.word, paths, cables, front, rear, Diagram.disk, Diagram.rotateDisk, h]

end Bundles

open Incidence

/-- For a finite connected incidence system, opening the wires of the
bundles at any allowed cut gives a spanning path problem equivalent to
alternating the switches and serving every clause. -/
theorem bundle_iff [Finite X] {live : X → Bool} (r : Perm X) (c : Perm {x // live x})
    (d : Bundles (Arm live)) (hc : Connected r c)
    (v : (d.paths (system r c)).Vertex) (hv : (d.paths (system r c)).OpenAt v) :
    let p := d.paths (system r c)
    Spans ((p.wiring v hv).Adj (Medial.advance (system r c))) (p.advance v) ↔ Satisfied r c :=
  Incidence.spans_iff _ hc

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires
