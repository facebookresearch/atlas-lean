/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WeightedSachs
import all Mathlib.GroupTheory.Perm.Cycle.Factors
import all Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

open SimpleGraph SimpleGraph.Sachs Finset Equiv Matrix Polynomial

-- A weighted four-cycle: two opposite edge pairs compete with one unoriented square.
private abbrev C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i.val % 2 ≠ j.val % 2
private instance : DecidableRel C4.Adj := inferInstanceAs
  (DecidableRel (fun i j : Fin 4 => i ≠ j ∧ (i.val % 2 ≠ j.val % 2 ∨ j.val % 2 ≠ i.val % 2)))
private def w (e : Sym2 (Fin 4)) : ℤ :=
  if e = s(0, 1) then 2 else if e = s(1, 2) then 3 else if e = s(2, 3) then 5 else 7
example : evaluate C4 w 0 = 1 ∧ evaluate C4 w 1 = 0 ∧ evaluate C4 w 2 = -87 ∧
    evaluate C4 w 3 = 0 ∧ evaluate C4 w 4 = 121 := by decide +kernel
example : (adjacency C4 w).charpoly.coeff 0 = 100 + 441 - 420 := by
  have h := evaluate_eq C4 w (k := 4) (by decide)
  exact h.symm.trans (by decide +kernel)
example : (figures C4).card = 8 := by decide +kernel
-- Exactly one spanning square has two orientations; each spanning edge-pair has one.
example : ((figures C4).filter fun F => (F.biUnion vertices).card = 4 ∧ F.card = 1).card = 1 ∧
    ((figures C4).filter fun F => (F.biUnion vertices).card = 4 ∧ F.card = 2).card = 2 := by
  decide +kernel

-- Codegree is measured from the leading term. For two vertices on a single edge,
-- the empty figure contributes to X², while the spanning edge contributes to X⁰.
example : let G := (⊤ : SimpleGraph (Fin 2))
    let w := fun _ : Sym2 (Fin 2) => (2 : ℤ)
    (adjacency G w).charpoly.coeff 2 = 1 ∧ (adjacency G w).charpoly.coeff 0 = -4 := by
  dsimp only
  constructor
  · exact (evaluate_eq _ _ (k := 0) (by decide)).symm.trans (by decide +kernel)
  · exact (evaluate_eq _ _ (k := 2) (by decide)).symm.trans (by decide +kernel)

-- Changing the sign of one triangle edge changes its constant term but not its edge-square term.
private abbrev T : SimpleGraph (Fin 3) := ⊤
private def tri (z : ℤ) (e : Sym2 (Fin 3)) : ℤ :=
  if e = s(0, 1) then 2 else if e = s(1, 2) then 3 else z
example : evaluate T (tri (-5)) 3 = 60 ∧ evaluate T (tri 5) 3 = -60 ∧
    evaluate T (tri (-5)) 2 = -38 ∧ evaluate T (tri 0) 2 = -13 := by decide +kernel
-- The same expansion works over a ring with zero divisors; no inverse of a weight is needed.
example : evaluate C4 (fun e => (w e : ZMod 6)) 4 = 1 := by decide +kernel
example : ((⊤ : SimpleGraph (Fin 0)).adjMatrix ℤ).charpoly.coeff 0 = 1 := by
  have h := unweighted (R := ℤ) (⊤ : SimpleGraph (Fin 0)) 0 (by decide)
  exact h.trans (by decide +kernel)

-- A mixed spanning figure consists of the triangle on 0,1,2 and the edge {3,4}.
-- Both components change the sign, but only the triangle gives an orientation factor.
private abbrev sameSide (i j : Fin 5) := (i.val < 3 ↔ j.val < 3)
private abbrev twoPieces : SimpleGraph (Fin 5) := fromRel sameSide
private instance : DecidableRel twoPieces.Adj := inferInstanceAs
  (DecidableRel (fun i j : Fin 5 => i ≠ j ∧ (sameSide i j ∨ sameSide j i)))
private def signedWeight (e : Sym2 (Fin 5)) : ℤ := if e = s(3, 4) then 3 else -1
set_option maxRecDepth 8192 in
example : (adjacency twoPieces signedWeight).charpoly.coeff 0 = -18 := by
  have h := evaluate_eq twoPieces signedWeight (k := 5) (by decide)
  exact h.symm.trans (by decide +kernel)
