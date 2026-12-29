/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The instance produced by the reduction

A well-formed monotone 3-SAT instance `(n, φ)` is sent to the edge list of the guarded join of
53 copies of the formula graph `Bphi φ` with four guards; every other instance is sent to a
malformed instance. Vertices are numbered by index arithmetic along the summands of
`PhiVertex φ` (`vertexEquiv`): in each copy first the guarded vertices, then the unguarded ones;
the four guards come after the last copy.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance)

namespace Internal.Reduction


/-- The occurrences of a formula: each literal with its label `3 j + k` (clause `j`,
position `k`). -/
def occs (φ : CNF) : List ((ℕ × Bool) × ℕ) :=
  φ.zipIdx.flatMap fun cj => cj.1.zipIdx.map fun lk => (lk.1, 3 * cj.2 + lk.2)

/-- The number of occurrences of the variable `x` with a label in `[lo, hi)`. -/
def inside (os : List ((ℕ × Bool) × ℕ)) (x lo hi : ℕ) : ℕ :=
  os.countP fun q => decide (q.1.1 = x) && !decide (q.2 < lo) && decide (q.2 < hi)

/-- The occurrence `q` follows `p` on the cycle of their variable: it is the next occurrence of
that variable, or the first one when `p` is the last. -/
def follows (os : List ((ℕ × Bool) × ℕ)) (p q : (ℕ × Bool) × ℕ) : Bool :=
  decide (q.1.1 = p.1.1) &&
    if inside os p.1.1 (p.2 + 1) os.length = 0 then decide (inside os p.1.1 0 q.2 = 0)
    else decide (p.2 < q.2) && decide (inside os p.1.1 (p.2 + 1) q.2 = 0)

/-- Clause number, position and sign of every occurrence, in label order. -/
def occList (φ : CNF) : List (ℕ × ℕ × Bool) :=
  φ.zipIdx.flatMap fun cj => cj.1.zipIdx.map fun lk => (cj.2, lk.2, lk.1.2)

/-- The rows of a pin and their slots `s` (with `s - 1`): row `r` meets the slots `r`, `r + 1`,
`r + 4` and `r + 10` modulo 23, with slot 23 instead of residue 0 for the steps by 1 and 10. -/
def pinTable : List (ℕ × ℕ × ℕ) :=
  ((List.range 23).flatMap fun r =>
    [(r, r), (r, if (r + 1) % 23 = 0 then 23 else (r + 1) % 23), (r, (r + 4) % 23),
      (r, if (r + 10) % 23 = 0 then 23 else (r + 10) % 23)]).map fun rs => (rs.1, rs.2, rs.2 - 1)

/-- The edges at the switches and connectors of one occurrence (clause `j`, position `k`,
sign `s`) in the copy starting at `B`, for `M` occurrences in all, except the edge from the
first switch back to its predecessor on the variable cycle. Guarded vertices come first in a
copy: limited vertices (switches `3 o + t`, link vertices `3 M + 2 o + i`), two families of
sinks (`5 M + 2 o + i`, `7 M + 2 o + i`), then the pins; the unguarded vertices start at
`220 M` (switches `3 o + t`, connectors `3 M + z`, pin rows `7 M + 23 p + r`). -/
def fixEdges (B M j k : ℕ) (s : Bool) : List (ℕ × ℕ) :=
  let o := 3 * j + k
  let nx := 3 * j + (if k < 2 then k + 1 else 0)
  let U := B + 220 * M
  let sw (t : ℕ) := U + 3 * o + t
  let cn (z : ℕ) := U + 3 * M + z
  let pa := B + 3 * M + 2 * o
  let s1 := B + 5 * M + 2 * o
  let s2 := B + 7 * M + 2 * o
  let cp (z : ℕ) := B + 124 * M + 24 * z + 1
  [(B + 3 * o + 0, sw 0), (if s then pa else s1, sw 0),
    (B + 3 * o + 1, sw 1), (B + 3 * o + 0, sw 1), (if s then s1 else pa, sw 1),
    (B + 3 * o + 2, sw 2), (B + 3 * o + 1, sw 2), (s1 + 1, sw 2),
    (pa, cn (2 * o)), (pa + 1, cn (2 * o)), (cp (2 * o), cn (2 * o)),
    (pa + 1, cn (2 * o + 1)), (B + 3 * nx, cn (2 * o + 1)), (cp (2 * o + 1), cn (2 * o + 1)),
    (B + 3 * o + 1, cn (2 * M + 2 * o)), (s2, cn (2 * M + 2 * o)),
    (cp (2 * M + 2 * o), cn (2 * M + 2 * o)),
    (B + 3 * o + 2, cn (2 * M + 2 * o + 1)), (s2 + 1, cn (2 * M + 2 * o + 1)),
    (cp (2 * M + 2 * o + 1), cn (2 * M + 2 * o + 1))]

/-- The edges at the rows of the pins of the five limited vertices of occurrence `o` in the
copy starting at `B`; slot 0 of such a pin is the limited vertex itself. -/
def limPins (B M o : ℕ) : List (ℕ × ℕ) :=
  [3 * o, 3 * o + 1, 3 * o + 2, 3 * M + 2 * o, 3 * M + 2 * o + 1].flatMap fun l =>
    pinTable.map fun rs =>
      (if rs.2.1 = 0 then B + l else B + 9 * M + 23 * l + rs.2.2,
        B + 220 * M + 7 * M + 23 * l + rs.1)

/-- The edges at the rows of the pins of the four connectors of occurrence `o` in the copy
starting at `B`. -/
def conPins (B M o : ℕ) : List (ℕ × ℕ) :=
  [2 * o, 2 * o + 1, 2 * M + 2 * o, 2 * M + 2 * o + 1].flatMap fun z =>
    pinTable.map fun rs =>
      (B + 124 * M + 24 * z + rs.2.1, B + 220 * M + 7 * M + 23 * (5 * M + z) + rs.1)

/-- The edges at the unguarded vertices of one occurrence, except the edge from its first switch
back to its predecessor on the variable cycle. -/
def occEdges (B M j k : ℕ) (s : Bool) : List (ℕ × ℕ) :=
  fixEdges B M j k s ++ limPins B M (3 * j + k) ++ conPins B M (3 * j + k)

/-- For a formula whose clauses all have exactly three literals, the edge list of the guarded
join of 53 copies of the formula graph of `φ`: in copy `c`, the edges at the unguarded vertices
of every occurrence, the edges closing the variable cycles, and the edges from the four guards to
the guarded vertices. -/
def edges (φ : CNF) : List (ℕ × ℕ) :=
  let M := 3 * φ.length
  let N := 1302 * φ.length
  let os := occs φ
  (List.range 53).flatMap fun c =>
    ((occList φ).flatMap fun q => occEdges (c * N) M q.1 q.2.1 q.2.2) ++
    (os.flatMap fun p => os.flatMap fun q =>
      if follows os p q then [(c * N + 3 * p.2 + 2, c * N + 220 * M + 3 * q.2)] else []) ++
    ((List.range (220 * M)).flatMap fun a =>
      [(53 * N, c * N + a), (53 * N + 1, c * N + a), (53 * N + 2, c * N + a),
        (53 * N + 3, c * N + a)])

/-- For a formula whose clauses all have exactly three literals, the number of vertices of the
guarded join of 53 copies of the formula graph of `φ`. -/
def size (φ : CNF) : ℕ := 53 * (1302 * φ.length) + 4

/-- A clause that is not a clause of a well-formed monotone 3-SAT instance with variables
below `n`. -/
def badClause (n : ℕ) (c : CNFClause) : Bool :=
  !decide (c.length = 3) || decide (0 < c.countP fun l => !decide (l.1 < n)) ||
    decide (0 < c.countP fun l => l.2) && decide (0 < c.countP fun l => !l.2)

/-- The instance produced from a monotone 3-SAT instance: the guarded join for a well-formed
instance, and a malformed instance otherwise. -/
def emit (i : MonotoneThreeSatInstance) : WeakRectangleVisibilityInstance :=
  if i.2.countP (badClause i.1) = 0 then (size i.2, edges i.2) else (1, [(0, 0)])

open Internal.Gadget in
/-- The numbering of the vertices of the guarded join of 53 copies of the formula graph on `m`
clauses: products and sums of finite types are numbered as by `finProdFinEquiv` and
`finSumFinEquiv`, copy `c` starts at `1302 m c`, and the guards come last. -/
def vertexEquiv (m : ℕ) : (Fin 53 × (A m ⊕ U m)) ⊕ Fin 4 ≃ Fin (53 * (1302 * m) + 4) :=
  let eOcc : Occ m ≃ Fin (m * 3) := finProdFinEquiv
  let eSw : Switch m ≃ Fin (m * 3 * 3) := (eOcc.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let ePr : PairIdx m ≃ Fin (m * 3 * 2) := (eOcc.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let eLim := (eSw.sumCongr ePr).trans finSumFinEquiv
  let eCon := (ePr.sumCongr ePr).trans finSumFinEquiv
  let ePin := (eLim.sumCongr eCon).trans finSumFinEquiv
  let eA := (eLim.sumCongr ((ePr.sumCongr ((ePr.sumCongr
    ((((eLim.prodCongr (Equiv.refl (Fin 23))).trans finProdFinEquiv).sumCongr
      ((eCon.prodCongr (Equiv.refl (Fin 24))).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  let eU := (eSw.sumCongr ((eCon.sumCongr ((ePin.prodCongr (Equiv.refl (Fin 23))).trans
    finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  let eV := (eA.sumCongr eU).trans finSumFinEquiv
  ((((Equiv.refl (Fin 53)).prodCongr eV).trans finProdFinEquiv).sumCongr
    (Equiv.refl (Fin 4))).trans finSumFinEquiv |>.trans (finCongr (by omega))

open Internal.Gadget in
/-- An orientation predicate on candidate pairs: the first vertex is a guard and the second a
guarded vertex, or the first is a guarded vertex and the second an unguarded one. It looks only
at the shapes of the two vertices, not at copies or adjacency, which are checked separately. -/
def Oriented {m : ℕ} : (Fin 53 × (A m ⊕ U m)) ⊕ Fin 4 → (Fin 53 × (A m ⊕ U m)) ⊕ Fin 4 → Prop
  | .inr _, .inl (_, .inl _) => True
  | .inl (_, .inl _), .inl (_, .inr _) => True
  | _, _ => False

end Internal.Reduction

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
