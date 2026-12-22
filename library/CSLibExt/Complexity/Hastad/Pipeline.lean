/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Game
public import CSLibExt.Complexity.Hastad.LocalTests
public import CSLibExt.Complexity.PCPTheorem.DinurAmplify
public import CSLibExt.TheoryOfComputation.ThreeXorToExactThreeCNF

/-!
# Håstad's reduction from 3-colorability to MAX-3SAT

The reduction composes four maps.

1. Dinur's gap amplification (`dinurFinalCSP`) maps a graph to a binary constraint system over
   `Fin 16` that is satisfiable when the graph is 3-colorable and has every assignment violate a
   constant fraction of its constraints otherwise.
2. `cspGame` turns a constraint system into the projection game whose left vertices are the
   constraints, labeled by pairs of values, and whose right vertices are the variables.
3. The game is repeated in parallel (`IGame.pow`) and its left alphabet padded
   (`IGame.padGame`).
4. `hastadSys` writes Håstad's long-code test on every edge as equations `x ⊕ y ⊕ z = b`, and the
   four-clause gadget (`xorSysCNF`) turns each equation into four 3-clauses.

## References

* [J. Håstad, *Some optimal inapproximability results* (Theorem 5.4, Theorem
  6.1)][hastad2001optimal]: the long-code test and the gadget reduction.
* [I. Dinur, *The PCP theorem by gap amplification* (Proposition 2.1; Corollary 4.2 and its
  proof)][dinur2005pcp]: the gap two-variable constraint problem the pipeline starts from.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open Cslib.Complexity.PCPTheorem
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-! ### From constraint systems to projection games -/

/-- **First satisfying pair.** The first pair `(a, b)` in lexicographic order with
`pred a b = true`, or `(0, 0)` if there is none. -/
def firstSat (pred : Fin 16 → Fin 16 → Bool) : Fin 16 × Fin 16 :=
  (((List.finRange 16).flatMap fun a => (List.finRange 16).map fun b => (a, b)).find?
    (fun ab => pred ab.1 ab.2)).getD (0, 0)

/-- **Normalized label of a constraint.** A label `l : Fin (16 * 16)` decodes to a pair
`(a, b)` by `finProdFinEquiv`; the normalized label is `(a, b)` if `pred a b = true` and
`firstSat pred` otherwise, so it satisfies `pred` whenever `pred` is satisfiable. -/
def normLabel (pred : Fin 16 → Fin 16 → Bool) (l : Fin (16 * 16)) : Fin 16 × Fin 16 :=
  if pred (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 then finProdFinEquiv.symm l
  else firstSat pred

/-- **Repaired constraint.** A constraint whose predicate has a satisfying pair is kept; a
constraint `(u, v, pred)` whose predicate has none becomes `(u, u, ≠)`, which no assignment
satisfies either. -/
def fixEdge (e : Edge16) : Edge16 :=
  if (List.finRange 16).any (fun a => (List.finRange 16).any (fun b => e.pred a b)) then e
  else ⟨e.u, e.u, fun a b => decide (a ≠ b)⟩

/-- **The constraint–variable game of a constraint system.** For a binary constraint system `C`
over `Fin 16`, the projection game whose left vertices are the constraints of `C` (by position),
with labels `Fin (16 * 16)` read as pairs of values, and whose right vertices are the variables of
`C`, with labels `Fin 16`. The `i`-th constraint, repaired to `(u, v, pred)` by `fixEdge`, gives
the two edges `(i, u, l ↦ (normLabel pred l).1)` and `(i, v, l ↦ (normLabel pred l).2)`. -/
def cspGame (C : RawCSP16) : IGame where
  nU := C.edges.length
  nV := C.numVars
  LA := 16 * 16
  LB := 16
  edges := C.edges.zipIdx.flatMap fun ei =>
    [(ei.2, (fixEdge ei.1).u, fun l => (normLabel (fixEdge ei.1).pred l).1),
     (ei.2, (fixEdge ei.1).v, fun l => (normLabel (fixEdge ei.1).pred l).2)]

/-! ### Håstad's test as a system of equations -/

/-- **Size of a folded left table.** A folded long code on `Fin LA` has `2 ^ (LA - 1)` free
entries. -/
def blkB (G : IGame) : ℕ := 2 ^ (G.LA - 1)

/-- **Size of a folded right table.** A folded long code on `Fin LB` has `2 ^ (LB - 1)` free
entries. -/
def blkA (G : IGame) : ℕ := 2 ^ (G.LB - 1)

/-- **Variable of a left table entry.** Entry `i` of the folded table of left vertex `u` is the
variable `u * blkB G + i`. -/
def varB (G : IGame) (u i : ℕ) : ℕ := u * blkB G + i

/-- **Variable of a right table entry.** Entry `j` of the folded table of right vertex `v` is the
variable `G.nU * blkB G + v * blkA G + j`, after all left table entries. -/
def varA (G : IGame) (v j : ℕ) : ℕ := G.nU * blkB G + v * blkA G + j

/-- **Number of variables of Håstad's system.** One variable per entry of each folded table:
`G.nU * blkB G + G.nV * blkA G`. -/
def numVars (G : IGame) : ℕ := G.nU * blkB G + G.nV * blkA G

/-- **Håstad's system of equations.** For each edge `(u, v, π)` of `G` and each local equation
`(j, i₁, i₂, b)` of `localTests p q G.LA G.LB π`, the equation
`varA G v j ⊕ varB G u i₁ ⊕ varB G u i₂ = b`. -/
def hastadSys (p q : ℕ) (G : IGame) : List XorConstraint :=
  G.edges.flatMap fun e => (localTests p q G.LA G.LB e.2.2).map fun t =>
    ⟨varA G e.2.1 t.1, varB G e.1 t.2.1, varB G e.1 t.2.2.1, t.2.2.2⟩

/-! ### The reduction -/

/-- **Parameters of the reduction.** `t` is Dinur's powering parameter, `k` the number of
parallel repetitions, `M` the padding factor, and `p / q` the noise rate of Håstad's test. -/
structure Params where
  /-- Dinur's powering parameter. -/
  t : ℕ
  /-- Number of parallel repetitions. -/
  k : ℕ
  /-- Padding factor of the left alphabet. -/
  M : ℕ
  /-- Numerator of the noise rate. -/
  p : ℕ
  /-- Denominator of the noise rate. -/
  q : ℕ

/-- **The projection game of a graph.** Dinur's constraint system of the graph encoded by `x`,
turned into its constraint–variable game, repeated `P.k` times in parallel, with its left
alphabet padded by the factor `P.M`. -/
def hastadGame (P : Params) (x : List Bool) : IGame :=
  ((cspGame (dinurFinalCSP P.t x)).pow P.k).prod (IGame.padGame P.M)

/-- **Håstad's MAX-3SAT instance of a graph.** The pair `(u, φ)` where `φ` is the four-clause
gadget CNF of Håstad's system on `hastadGame P x` and `u` is the all-true bitstring whose length is
the number of variables of that system. -/
def hastadInstance (P : Params) (x : List Bool) : List Bool × Cslib.Logic.LegacyPL.CNF :=
  (List.replicate (numVars (hastadGame P x)) true,
    xorSysCNF (hastadSys P.p P.q (hastadGame P x)))

end Cslib.Complexity.Hastad
