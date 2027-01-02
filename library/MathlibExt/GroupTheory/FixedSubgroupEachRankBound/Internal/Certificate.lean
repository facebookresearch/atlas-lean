/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Certificates for representatives on trees

Finite data describing a tree with a free action of a free group on the edges and a map of the
tree, and a Boolean check of the conditions. A symbol `(w, j, b)` stands for an end of the edge
`w • e_j`, the initial one if `b` is false, and also for this edge, oriented away from that end.
Edge indices are read modulo the number of orbits of edges.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- An end of an edge, or an oriented edge. -/
public abbrev Sy (n : ℕ) : Type := Word n × ℕ × Bool

/-- Finite data that describe a tree with an action of a free group and a map of the tree. -/
public abbrev Code (n : ℕ) : Type :=
  ℕ × List (List (Sy n)) × List (List (Sy n)) × List (List (Sy n)) × List (Word n) × List ℕ × ℕ

variable {n : ℕ}

/-- The number of orbits of edges. -/
@[expose] public def cm (C : Code n) : ℕ := C.1
/-- The path from the base vertex to its image under a generator. -/
@[expose] public def cP (C : Code n) (i : ℕ) : List (Sy n) := C.2.1.getD i []
/-- The path from the base vertex to the initial vertex of an edge. -/
@[expose] public def cQ (C : Code n) (j : ℕ) : List (Sy n) := C.2.2.1.getD j []
/-- The path on the image of an edge. -/
@[expose] public def cI (C : Code n) (j : ℕ) : List (Sy n) := C.2.2.2.1.getD j []
/-- The words used to check that orbits of vertices meet both sides of every edge. -/
@[expose] public def cT (C : Code n) : List (Word n) := C.2.2.2.2.1
/-- The length of an edge. -/
@[expose] public def cl (C : Code n) (j : ℕ) : ℕ := C.2.2.2.2.2.1.getD j 0
/-- The number `S` in the test of the lengths. Unless the image of every representative edge is
listed as a single edge, the lengths must be between `1` and `S` and grow under the map at least by
the factor `1 + 1 / S`. -/
@[expose] public def cS (C : Code n) : ℕ := C.2.2.2.2.2.2

/-- Translate a path by a word. -/
@[expose] public def shift (u : Word n) (L : List (Sy n)) : List (Sy n) :=
  L.map fun s => (u ++ s.1, s.2)

/-- The other end of the edge. -/
@[expose] public def flp (s : Sy n) : Sy n := (s.1, s.2.1, !s.2.2)

/-- The reversed path. -/
@[expose] public def rv (L : List (Sy n)) : List (Sy n) := (L.map flp).reverse

/-- One step of `coc`: from the path `L` for a word `w`, the path for the word `x :: w`. -/
@[expose] public def cocStep (C : Code n) (x : Fin n × Bool) (L : List (Sy n)) : List (Sy n) :=
  if x.2 then cP C x.1 ++ shift [x] L else shift [x] (rv (cP C x.1) ++ L)

/-- The path from the base vertex to its image under a word. -/
@[expose] public def coc (C : Code n) (w : Word n) : List (Sy n) := w.foldr (cocStep C) []

/-- The path from the base vertex to the end given by a symbol. -/
@[expose] public def pos (C : Code n) (s : Sy n) : List (Sy n) :=
  coc C s.1 ++ shift s.1 (cQ C (s.2.1 % cm C)) ++ if s.2.2 then [(s.1, s.2.1, false)] else []

/-- The edge of a symbol. -/
@[expose] public def key (C : Code n) (s : Sy n) : Word n × ℕ :=
  (FreeGroup.reduce s.1, s.2.1 % cm C)

/-- How often an edge occurs. -/
@[expose] public def occ (C : Code n) (L : List (Sy n)) (k : Word n × ℕ) : ℕ :=
  (L.map (key C)).count k

/-- Every edge occurs an even number of times. -/
@[expose] public def evB (C : Code n) (L : List (Sy n)) : Bool :=
  L.all fun s => decide (occ C L (key C s) % 2 = 0)

/-- Two symbols stand for the same vertex. -/
@[expose] public def eqvB (C : Code n) (x y : Sy n) : Bool := evB C (pos C x ++ pos C y)

/-- Substitute the words in `A` for the generators. -/
@[expose] public def sbst (A : List (Word n)) (w : Word n) : Word n :=
  Equation.subst (w.map fun x => (Sum.inr (x.1 : ℕ), x.2)) A

/-- The default symbol, which stands for the base vertex. -/
@[expose] public def s₀ : Sy n := ([], 0, false)

/-- The image of a vertex, and the first edge of the image of an oriented edge. -/
@[expose] public def fs (A : List (Word n)) (C : Code n) (s : Sy n) : Sy n :=
  let e := (if s.2.2 then rv (cI C (s.2.1 % cm C)) else cI C (s.2.1 % cm C)).getD 0 s₀
  (sbst A s.1 ++ e.1, e.2)

/-- The symbols stand for the same vertex, and so do their images. -/
@[expose] public def eqfB (A : List (Word n)) (C : Code n) (x y : Sy n) : Bool :=
  eqvB C x y && eqvB C (fs A C x) (fs A C y)

/-- The start vertices to be compared along a path. -/
@[expose] public def lft (x : Sy n) (L : List (Sy n)) : List (Sy n) := x :: L.map flp
/-- The end vertices to be compared along a path. -/
@[expose] public def rgt (L : List (Sy n)) (y : Sy n) : List (Sy n) := L ++ [y]

/-- The list is a path from `x` to `y`, and the symbols compared along it have the same images. -/
@[expose] public def pathF (A : List (Word n)) (C : Code n) (x : Sy n) (L : List (Sy n))
    (y : Sy n) : Bool :=
  (List.range (L.length + 1)).all fun k => eqfB A C ((lft x L).getD k s₀) ((rgt L y).getD k s₀)

/-- The list is a path from `x` to `y`. -/
@[expose] public def pathV (C : Code n) (x : Sy n) (L : List (Sy n)) (y : Sy n) : Bool :=
  (List.range (L.length + 1)).all fun k => eqvB C ((lft x L).getD k s₀) ((rgt L y).getD k s₀)

/-- The test of the paths from the base vertex to its images under the generators. -/
@[expose] public def chk1 (A : List (Word n)) (C : Code n) : Bool :=
  (List.finRange n).all fun i => pathF A C s₀ (cP C i) ([(i, true)], 0, false)

/-- The test of the paths from the base vertex to the edges. -/
@[expose] public def chk2 (A : List (Word n)) (C : Code n) : Bool :=
  (List.range (cm C)).all fun j => pathF A C s₀ (cQ C j) ([], j, false)

/-- The images of the edges are nonempty paths between the images of their ends. -/
@[expose] public def chk3 (A : List (Word n)) (C : Code n) : Bool :=
  (List.range (cm C)).all fun j => !(cI C j).isEmpty &&
    pathV C (fs A C ([], j, false)) (cI C j) (fs A C ([], j, true))

/-- The side of the edge `(1, j)` on which the vertex `s` lies. -/
@[expose] public def sideB (C : Code n) (j : ℕ) (s : Sy n) : Bool :=
  decide (occ C (pos C s ++ pos C ([], j, false)) ([], j) % 2 = 1)

/-- Every orbit of vertices meets both sides of every edge. -/
@[expose] public def chk4 (C : Code n) : Bool :=
  (List.range (cm C)).all fun j => (List.range (cm C)).all fun j' =>
    (cT C).any (fun w => sideB C j (w, j', false)) &&
    (cT C).any (fun w => !sideB C j (w, j', false)) &&
    (cT C).any (fun w => sideB C j (w, j', true)) &&
    (cT C).any (fun w => !sideB C j (w, j', true))

/-- The images of the edges take legal turns. -/
@[expose] public def chk5 (A : List (Word n)) (C : Code n) : Bool :=
  (List.range (cm C)).all fun j => (List.range ((cI C j).length - 1)).all fun k =>
    !decide (key C ((fs A C)^[2 * cm C] (flp ((cI C j).getD k s₀))) =
      key C ((fs A C)^[2 * cm C] ((cI C j).getD (k + 1) s₀)))

/-- The edges are mapped to edges, or all edges are stretched. -/
@[expose] public def chk6 (C : Code n) : Bool :=
  ((List.range (cm C)).all fun j => decide ((cI C j).length = 1)) ||
  (List.range (cm C)).all fun j => decide (1 ≤ cl C j) && decide (cl C j ≤ cS C) &&
    decide ((cS C + 1) * cl C j ≤ cS C * ((cI C j).map fun s => cl C (s.2.1 % cm C)).sum)

/-- The check of a certificate for the automorphism with generator images `A`. -/
@[expose] public def chkB (A : List (Word n)) (C : Code n) : Bool :=
  decide (1 ≤ cm C) && chk1 A C && chk2 A C && chk3 A C && chk4 C && chk5 A C && chk6 C

/-- The total length of the words in a list of paths. -/
@[expose] public def tot (L : List (List (Sy n))) : ℕ :=
  (L.map fun l => (l.map fun s => s.1.length).sum).sum

/-- The size of a certificate. -/
@[expose] public def size (C : Code n) : ℕ :=
  2 * cm C + cS C + 1 + 2 * (tot C.2.1 + tot C.2.2.1 + tot C.2.2.2.1)

end MetaMathlibExt.FreeSplitting.Internal.Cert
