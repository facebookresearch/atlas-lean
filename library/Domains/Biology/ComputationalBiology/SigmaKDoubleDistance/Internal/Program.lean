/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Reduction
public import Mathlib.Data.List.GetD
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# The reduction as a polynomial-time program

Nodes are coded by tuples of natural numbers, and the reduction is written as a program on these
codes, with the number `N` of switches per polygon fixed. Each step of the program is
polynomial-time in the source instance. `ProgramCorrect` shows that, for `N = m + 1` with `m ≥ 3`,
the program returns the instance and the bound of the reduction on every well-formed instance.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

open MetaMathlibExt
open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-- Codes of nodes of one copy: kind, then up to three parameters. -/
abbrev NC := ℕ × ℕ × ℕ × ℕ

/-- Codes of nodes of the completed network: kind, copy or path, and node or position. -/
abbrev CC := ℕ × ℕ × NC

/-- Source instances. -/
abbrev Src := IndependentSetCubicPlanarInstance

/-- The `e`-th listed edge, or `(0, 0)` when there is none. -/
abbrev zEdge (z : Src) (e : ℕ) : ℕ × ℕ := edgeAt z e

/-- The end `d` of the edge `e`. -/
def zEnds (z : Src) (e d : ℕ) : ℕ := if d = 0 then (zEdge z e).1 else (zEdge z e).2

/-- The `s`-th edge at `v`. -/
def zInc (z : Src) (v s : ℕ) : ℕ :=
  ((List.range z.2.1.length).filter fun e =>
    decide ((zEdge z e).1 = v) || decide ((zEdge z e).2 = v)).getD s 0

/-- The end, `0` or `1`, of the `s`-th edge at `v` at which `v` lies. -/
def zSide (z : Src) (v s : ℕ) : ℕ := if zEnds z (zInc z v s) 0 = v then 0 else 1

/-- The slot of the edge `e` at its end `d`. -/
def zSlotAt (z : Src) (e d : ℕ) : ℕ :=
  if zInc z (zEnds z e d) 0 = e then 0 else if zInc z (zEnds z e d) 1 = e then 1 else 2

/-- The code of the node at position `t` of the chain of `v` through slot `s`. -/
def zSpine (N : ℕ) (z : Src) (v s t : ℕ) : NC :=
  if t < 2 then (0, v, s + t, 0)
  else if t + 1 < 6 * N - 11 - s then (1, v, s, t)
  else (2, zInc z v s, t + 1 - (6 * N - 11 - s), 0)

/-- The first position of window `i` of a chain through slot `s`. -/
abbrev zStart (N s i : ℕ) : ℕ := start N s i

/-- The windows among the first five that end at position `t`. -/
def zEnding (N s t : ℕ) : List ℕ := (List.range 5).filter fun i => zStart N s i + N - 1 = t

/-- The windows other than the first that start at position `t`. -/
def zStarting (N s t : ℕ) : List ℕ := [1, 2, 3, 4, 5].filter fun i => zStart N s i = t

/-- The answer for a free slot. -/
def noOut : ℕ × NC × ℕ := (0, (0, 0, 0, 0), 0)

/-- Out-adjacencies of junction nodes. -/
def zOutJ (N : ℕ) (z : Src) (v j c : ℕ) : ℕ × NC × ℕ :=
  if c = 0 then
    if j + 1 < N then (1, (0, v, j + 1, 0), 0)
    else if 0 < j ∧ j < 4 then (1, zSpine N z v (j - 1) 2, 0) else noOut
  else
    if j + 1 = N then (1, (0, v, 0, 0), 0)
    else if 0 < j ∧ j < 4 then (1, zSpine N z v (j - 1) 2, 0) else noOut

/-- Out-adjacencies of chain nodes. -/
def zOutC (N : ℕ) (z : Src) (v s t c : ℕ) : ℕ × NC × ℕ :=
  if c = 0 then
    (1, zSpine N z v s (t + 1), if t + 2 = 6 * N - 11 - s then zSide z v s else 0)
  else
    if (zEnding N s t).isEmpty then noOut
    else (1, zSpine N z v s (zStart N s ((zEnding N s t).headD 0)), 1)

/-- Out-adjacencies of merge nodes. -/
def zOutM (N : ℕ) (z : Src) (e t c : ℕ) : ℕ × NC × ℕ :=
  if c = 0 then
    if t = 0 then (1, (2, e, 1, 0), 0)
    else (1, zSpine N z (zEnds z e 0) (zSlotAt z e 0) (zStart N (zSlotAt z e 0) 5), 1)
  else
    if t = 0 then noOut
    else (1, zSpine N z (zEnds z e 1) (zSlotAt z e 1) (zStart N (zSlotAt z e 1) 5), 1)

/-- The out-table on codes: whether the slot is used, and the code of the node and the in-slot
reached. -/
def zOut (N : ℕ) (z : Src) (u : NC) (c : ℕ) : ℕ × NC × ℕ :=
  if u.1 = 0 then zOutJ N z u.2.1 u.2.2.1 c
  else if u.1 = 1 then zOutC N z u.2.1 u.2.2.1 u.2.2.2 c
  else zOutM N z u.2.1 u.2.2.1 c

/-- Whether an in-slot is free. -/
def zInFree (N : ℕ) (u : NC) (d : ℕ) : Bool :=
  !decide (d = 0) &&
    if u.1 = 0 then decide (2 < u.2.2.1)
    else if u.1 = 1 then (zStarting N u.2.2.1 u.2.2.2).isEmpty
    else !decide (u.2.2.1 = 0)

/-- Slots and positions of chain nodes. -/
def chainIdx (N : ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun s => (List.range (last N s - 3)).map fun t => (s, t + 2)

/-- The vertices less than the number of edges. In a cubic graph these are all vertices, since it
has at least as many edges as vertices. -/
def zVerts (z : Src) : List ℕ := (List.range z.2.1.length).filter fun v => decide (v < z.1)

/-- The coded nodes of one copy. -/
def zNodes1 (N : ℕ) (z : Src) : List NC :=
  ((zVerts z).flatMap fun v => (List.range N).map fun j => (0, v, j, 0)) ++
  ((zVerts z).flatMap fun v => (chainIdx N).map fun st => (1, v, st.1, st.2)) ++
  (List.range z.2.1.length).flatMap fun e => [(2, e, 0, 0), (2, e, 1, 0)]

/-- The coded slots of one copy. -/
def zSlots (N : ℕ) (z : Src) : List (NC × ℕ) := (zNodes1 N z).flatMap fun u => [(u, 0), (u, 1)]

/-- The coded free out-slots. -/
def zFreeOut (N : ℕ) (z : Src) : List (NC × ℕ) :=
  (zSlots N z).filter fun x => decide ((zOut N z x.1 x.2).1 = 0)

/-- The coded free in-slots. -/
def zFreeIn (N : ℕ) (z : Src) : List (NC × ℕ) := (zSlots N z).filter fun x => zInFree N x.1 x.2

/-- The potential of a coded node. -/
def zphi (N : ℕ) (u : NC) : ℕ :=
  if u.1 = 0 then u.2.2.1 else if u.1 = 1 then u.2.2.1 + u.2.2.2 else 6 * N - 12 + u.2.2.1

/-- The `p`-th free out-slot. -/
def zpx (N : ℕ) (z : Src) (p : ℕ) : NC × ℕ := (zFreeOut N z).getD p ((0, 0, 0, 0), 0)

/-- The `p`-th free in-slot. -/
def zpy (N : ℕ) (z : Src) (p : ℕ) : NC × ℕ := (zFreeIn N z).getD p ((0, 0, 0, 0), 0)

/-- The number of steps of the `p`-th filler path. -/
def zpF (N : ℕ) (z : Src) (p : ℕ) : ℕ :=
  zphi N (zpy N z p).1 + N * (6 + (zphi N (zpx N z p).1 - zphi N (zpy N z p).1)) -
    zphi N (zpx N z p).1

/-- The coded node `j` of the `p`-th filler path. -/
def zfillN (p j : ℕ) : CC := (1, p, (j, 0, 0, 0))

/-- The coded nodes of the `p`-th filler path. -/
def zfill (N : ℕ) (z : Src) (p : ℕ) : List CC :=
  ((List.range (6 * N * N + 12 * N)).filter fun j => decide (j + 1 < zpF N z p)).map (zfillN p)

/-- The coded nodes of the completed network. -/
def zcnodes (N : ℕ) (z : Src) : List CC :=
  ((zNodes1 N z).map fun u => (0, 0, u)) ++ ((zNodes1 N z).map fun u => (0, 1, u)) ++
  (List.range (zFreeOut N z).length).flatMap (zfill N z)

/-- The map `cnx` of the completed network on codes. For `N ≥ 4` and a well-formed source instance
it is a port permutation. -/
def zcnx (N : ℕ) (z : Src) (x : CC) (c : ℕ) : CC × ℕ :=
  if x.1 = 0 then
    if (zOut N z x.2.2 c).1 = 0 then (zfillN ((zFreeOut N z).idxOf (x.2.2, c)) 0, x.2.1)
    else ((0, x.2.1, (zOut N z x.2.2 c).2.1), (zOut N z x.2.2 c).2.2)
  else
    if x.2.2.1 + 2 < zpF N z x.2.1 then (zfillN x.2.1 (x.2.2.1 + 1), c)
    else ((0, c, (zpy N z x.2.1).1), (zpy N z x.2.1).2)

/-- The map `zcnx` on positions. For `N ≥ 4` and a well-formed source instance it is a port
permutation. -/
abbrev zport (N : ℕ) (z : Src) (q c : ℕ) : ℕ × ℕ :=
  nxL (zcnodes N z) (1, 0, (0, 0, 0, 0)) (zcnx N z) q c

/-- A pair of numbers in increasing order. -/
def sortPair (a b : ℕ) : ℕ × ℕ := if b < a then (b, a) else (a, b)

/-- The pair of the odd port `(q, c)` and the port it is sent to, smaller extremity first. -/
def zpair (N : ℕ) (z : Src) (q c : ℕ) : ℕ × ℕ :=
  sortPair (4 * q + 2 * c + 1) (4 * (zport N z q c).1 + 2 * (zport N z q c).2)

/-- The reduction as a program: the families in unary, the singular and the duplicated adjacency
list, and the bound. -/
def zRed (N : ℕ) (z : Src) : (List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ :=
  (((zcnodes N z).map fun _ => true,
    (List.range (zcnodes N z).length).map fun q => (2 * q, 2 * q + 1),
    (List.range (zcnodes N z).length).flatMap fun q => [zpair N z q 0, zpair N z q 1]),
    4 * (zcnodes N z).length - 4 * (z.2.2 + 6 * z.2.1.length))

/-- The same pair in the linear instance. -/
def zpairLin (N : ℕ) (z : Src) (q c : ℕ) : ℕ × ℕ :=
  sortPair (8 * q + 2 * c + 4) (8 * (zport N z q c).1 + 2 * (zport N z q c).2 + 1)

/-- The reduction for linear genomes as a program. -/
def zRedLin (N : ℕ) (z : Src) : (List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ :=
  (((zcnodes N z).flatMap fun _ => [true, true],
    (List.range (zcnodes N z).length).map fun q => (4 * q + 1, 4 * q + 2),
    (List.range (zcnodes N z).length).flatMap fun q => [zpairLin N z q 0, zpairLin N z q 1]),
    4 * (zcnodes N z).length - 4 * (z.2.2 + 6 * z.2.1.length))

/-! ### Running time -/

variable {α : Type} [BitstringEncoding α] {z : α → Src} {u : α → NC} {x : α → CC}
  {a b c d e j p q s t v : α → ℕ} {N : ℕ}

@[local fun_prop]
private theorem poly_zEdge (hz : PolyRaw z) (he : PolyRaw e) :
    PolyRaw fun a => zEdge (z a) (e a) := by
  unfold zEdge edgeAt; fun_prop

@[local fun_prop]
private theorem poly_zEnds (hz : PolyRaw z) (he : PolyRaw e) (hd : PolyRaw d) :
    PolyRaw fun a => zEnds (z a) (e a) (d a) := by
  unfold zEnds; fun_prop

@[local fun_prop]
private theorem poly_zInc (hz : PolyRaw z) (hv : PolyRaw v) (hs : PolyRaw s) :
    PolyRaw fun a => zInc (z a) (v a) (s a) := by
  unfold zInc; fun_prop

@[local fun_prop]
private theorem poly_zSide (hz : PolyRaw z) (hv : PolyRaw v) (hs : PolyRaw s) :
    PolyRaw fun a => zSide (z a) (v a) (s a) := by
  unfold zSide; fun_prop

@[local fun_prop]
private theorem poly_zSlotAt (hz : PolyRaw z) (he : PolyRaw e) (hd : PolyRaw d) :
    PolyRaw fun a => zSlotAt (z a) (e a) (d a) := by
  unfold zSlotAt; fun_prop

@[local fun_prop]
private theorem poly_zSpine (hz : PolyRaw z) (hv : PolyRaw v) (hs : PolyRaw s) (ht : PolyRaw t) :
    PolyRaw fun a => zSpine N (z a) (v a) (s a) (t a) := by
  unfold zSpine; fun_prop

@[local fun_prop]
private theorem poly_zStart (hs : PolyRaw s) (hj : PolyRaw j) :
    PolyRaw fun a => zStart N (s a) (j a) := by
  unfold zStart start; fun_prop

@[local fun_prop]
private theorem poly_zEnding (hs : PolyRaw s) (ht : PolyRaw t) :
    PolyRaw fun a => zEnding N (s a) (t a) := by
  unfold zEnding; fun_prop

@[local fun_prop]
private theorem poly_zStarting (hs : PolyRaw s) (ht : PolyRaw t) :
    PolyRaw fun a => zStarting N (s a) (t a) := by
  unfold zStarting; fun_prop

@[local fun_prop]
private theorem poly_zOutJ (hz : PolyRaw z) (hv : PolyRaw v) (hj : PolyRaw j) (hc : PolyRaw c) :
    PolyRaw fun a => zOutJ N (z a) (v a) (j a) (c a) := by
  unfold zOutJ noOut; fun_prop

@[local fun_prop]
private theorem poly_zOutC (hz : PolyRaw z) (hv : PolyRaw v) (hs : PolyRaw s) (ht : PolyRaw t)
    (hc : PolyRaw c) : PolyRaw fun a => zOutC N (z a) (v a) (s a) (t a) (c a) := by
  unfold zOutC noOut; fun_prop

@[local fun_prop]
private theorem poly_zOutM (hz : PolyRaw z) (he : PolyRaw e) (ht : PolyRaw t) (hc : PolyRaw c) :
    PolyRaw fun a => zOutM N (z a) (e a) (t a) (c a) := by
  unfold zOutM noOut; fun_prop

@[local fun_prop]
private theorem poly_zOut (hz : PolyRaw z) (hu : PolyRaw u) (hc : PolyRaw c) :
    PolyRaw fun a => zOut N (z a) (u a) (c a) := by
  unfold zOut; fun_prop

@[local fun_prop]
private theorem poly_zInFree (hu : PolyRaw u) (hd : PolyRaw d) :
    PolyRaw fun a => zInFree N (u a) (d a) := by
  unfold zInFree; fun_prop

@[local fun_prop]
private theorem poly_zVerts (hz : PolyRaw z) : PolyRaw fun a => zVerts (z a) := by
  unfold zVerts; fun_prop

@[local fun_prop]
private theorem poly_zNodes1 (hz : PolyRaw z) : PolyRaw fun a => zNodes1 N (z a) := by
  unfold zNodes1; fun_prop

@[local fun_prop]
private theorem poly_zSlots (hz : PolyRaw z) : PolyRaw fun a => zSlots N (z a) := by
  unfold zSlots; fun_prop

@[local fun_prop]
private theorem poly_zFreeOut (hz : PolyRaw z) : PolyRaw fun a => zFreeOut N (z a) := by
  unfold zFreeOut; fun_prop

@[local fun_prop]
private theorem poly_zFreeIn (hz : PolyRaw z) : PolyRaw fun a => zFreeIn N (z a) := by
  unfold zFreeIn; fun_prop

@[local fun_prop]
private theorem poly_zphi (hu : PolyRaw u) : PolyRaw fun a => zphi N (u a) := by
  unfold zphi; fun_prop

@[local fun_prop]
private theorem poly_zpx (hz : PolyRaw z) (hp : PolyRaw p) :
    PolyRaw fun a => zpx N (z a) (p a) := by
  unfold zpx; fun_prop

@[local fun_prop]
private theorem poly_zpy (hz : PolyRaw z) (hp : PolyRaw p) :
    PolyRaw fun a => zpy N (z a) (p a) := by
  unfold zpy; fun_prop

@[local fun_prop]
private theorem poly_zpF (hz : PolyRaw z) (hp : PolyRaw p) :
    PolyRaw fun a => zpF N (z a) (p a) := by
  unfold zpF; fun_prop

@[local fun_prop]
private theorem poly_zfillN (hp : PolyRaw p) (hj : PolyRaw j) :
    PolyRaw fun a => zfillN (p a) (j a) := by
  unfold zfillN; fun_prop

@[local fun_prop]
private theorem poly_zfill (hz : PolyRaw z) (hp : PolyRaw p) :
    PolyRaw fun a => zfill N (z a) (p a) := by
  have h1 : PolyRaw fun q : α × ℕ => zpF N (z q.1) (p q.1) := by fun_prop
  have h2 : PolyRaw fun q : α × ℕ => decide (q.2 + 1 < zpF N (z q.1) (p q.1)) :=
    .decide_lt (by fun_prop) h1
  have h3 : PolyRaw fun q : α × ℕ => zfillN (p q.1) q.2 := by fun_prop
  exact .listMap (.filter_comp (.const _) h2) h3

@[local fun_prop]
private theorem poly_zcnodes (hz : PolyRaw z) : PolyRaw fun a => zcnodes N (z a) := by
  have h1 : PolyRaw fun q : α × NC => ((0, 0, q.2) : CC) := by fun_prop
  have h2 : PolyRaw fun q : α × NC => ((0, 1, q.2) : CC) := by fun_prop
  have h3 : PolyRaw fun q : α × ℕ => zfill N (z q.1) q.2 := by fun_prop
  have h4 : PolyRaw fun a => List.range (zFreeOut N (z a)).length := by fun_prop
  exact .append (.append (.listMap (poly_zNodes1 hz) h1) (.listMap (poly_zNodes1 hz) h2))
    (.listFlatMap h4 h3)

@[local fun_prop]
private theorem poly_zcnx (hz : PolyRaw z) (hx : PolyRaw x) (hc : PolyRaw c) :
    PolyRaw fun a => zcnx N (z a) (x a) (c a) := by
  have h1 : PolyRaw fun a => zOut N (z a) (x a).2.2 (c a) := by fun_prop
  have h2 : PolyRaw fun a => (zFreeOut N (z a)).idxOf ((x a).2.2, c a) := by fun_prop
  have h3 : PolyRaw fun a => zpF N (z a) (x a).2.1 := by fun_prop
  have h4 : PolyRaw fun a => zpy N (z a) (x a).2.1 := by fun_prop
  have h5 : PolyRaw fun a => zfillN ((zFreeOut N (z a)).idxOf ((x a).2.2, c a)) 0 :=
    poly_zfillN h2 (.const _)
  have h6 : PolyRaw fun a => zfillN (x a).2.1 ((x a).2.2.1 + 1) := by fun_prop
  have h7 : PolyRaw fun a => (x a).2.1 := by fun_prop
  refine .ite_comp (by fun_prop) (.ite_comp (.decide_eq (.fst_comp h1) (.const _)) (.pair h5 h7)
    (.pair (.pair (.const _) (.pair h7 (.fst_comp (.snd_comp h1)))) (.snd_comp (.snd_comp h1))))
    (.ite_comp (.decide_lt (by fun_prop) h3) (.pair h6 hc)
      (.pair (.pair (.const _) (.pair hc (.fst_comp h4))) (.snd_comp h4)))

@[local fun_prop]
private theorem poly_zport (hz : PolyRaw z) (hq : PolyRaw q) (hc : PolyRaw c) :
    PolyRaw fun a => zport N (z a) (q a) (c a) := by
  unfold zport nxL; fun_prop

@[local fun_prop]
private theorem poly_sortPair (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun y => sortPair (a y) (b y) := by
  unfold sortPair; fun_prop

@[local fun_prop]
private theorem poly_zpair (hz : PolyRaw z) (hq : PolyRaw q) (hc : PolyRaw c) :
    PolyRaw fun a => zpair N (z a) (q a) (c a) := by
  unfold zpair; fun_prop

@[local fun_prop]
private theorem poly_zpairLin (hz : PolyRaw z) (hq : PolyRaw q) (hc : PolyRaw c) :
    PolyRaw fun a => zpairLin N (z a) (q a) (c a) := by
  unfold zpairLin; fun_prop

/-- For each fixed `N`, an output assembled as in both programs, from a list `f` of families,
singular pairs `g` and duplicated pairs `p`, is computed in polynomial time if `f`, `g` and `p`
are. -/
private theorem poly_output {f : Src → List Bool} {g : ℕ → ℕ × ℕ} {p : Src → ℕ → ℕ → ℕ × ℕ}
    (hf : PolyRaw f) (hg : PolyRaw fun q : Src × ℕ => g q.2)
    (hp : ∀ c, PolyRaw fun q : Src × ℕ => p q.1 q.2 c) :
    PolyRaw fun z : Src => ((f z, (List.range (zcnodes N z).length).map g,
      (List.range (zcnodes N z).length).flatMap fun q => [p z q 0, p z q 1]),
      4 * (zcnodes N z).length - 4 * (z.2.2 + 6 * z.2.1.length)) := by
  have h0 : PolyRaw fun z : Src => zcnodes N z := poly_zcnodes .id
  have h1 : PolyRaw fun z : Src => List.range (zcnodes N z).length := .range_length_comp h0
  have h2 : PolyRaw fun z : Src => 4 * (z.2.2 + 6 * z.2.1.length) := by fun_prop
  exact .pair (.pair hf (.pair (.listMap h1 hg)
    (.listFlatMap h1 (.cons (hp 0) (.cons (hp 1) .nil)))))
    (.natSub (.natMul (.const _) (.length_comp h0)) h2)

/-- **The program runs in polynomial time**, for each fixed `N`. -/
theorem poly_zRed (N : ℕ) : PolyRaw (zRed N) :=
  poly_output (.listMap (poly_zcnodes .id) (.const _)) (by fun_prop) fun c => by fun_prop

/-- **The program for linear genomes runs in polynomial time**, for each fixed `N`. -/
theorem poly_zRedLin (N : ℕ) : PolyRaw (zRedLin N) :=
  poly_output (.listFlatMap (poly_zcnodes .id) (.const _)) (by fun_prop) fun c => by fun_prop

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
