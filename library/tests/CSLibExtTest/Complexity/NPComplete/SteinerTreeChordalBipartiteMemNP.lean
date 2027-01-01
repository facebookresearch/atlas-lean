/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP

/-!
# Tests for Steiner tree in chordal bipartite graphs

The path on four vertices needs a cut in each direction; closing it to a square removes both
obligations. Closing it via two new vertices instead defeats every proposed cut.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance joins)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

private def path : SteinerTreeInstance := (4, [(0, 1, 1), (2, 1, 1), (2, 3, 1)], [0, 3], 4)

private def cuts (k : ℕ) (t : List (List ℕ)) : Cert := (k, [0, 1, 2, 3], [0, 2], t)

example : valid path (cuts 3 [[0], [3]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked, joins]

example : ¬ valid path (cuts 3 [[0]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked, joins]

example : ¬ valid path (cuts 4 [[0], [3]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked, joins]

example : valid (4, (0, 3, 1) :: path.2.1, [0, 3], 4) (cuts 3 []) := by
  simp [valid, path, cuts, triple, separates, allowed, linked, joins]

private def hexagon : Edges := [(3, 4, 1), (4, 5, 1), (5, 0, 1)] ++ path.2.1

example (S : List ℕ) : ¬ separates hexagon [0, 1, 2, 3, 4, 5] 0 1 2 3 S := by
  rintro ⟨h3, h0, h⟩
  have step (x y : ℕ) (hx : x ∈ [0, 1, 2, 3, 4, 5]) (hy : y ∈ [0, 1, 2, 3, 4, 5])
      (he : linked hexagon x y) (px : allowed (linked hexagon) 0 1 2 3 x)
      (py : allowed (linked hexagon) 0 1 2 3 y) := (h x hx y hy he px py).mp
  refine h0 (step 5 0 ?_ ?_ ?_ ?_ ?_ (step 4 5 ?_ ?_ ?_ ?_ ?_ (step 3 4 ?_ ?_ ?_ ?_ ?_ h3)))
  all_goals simp [allowed, linked, joins, hexagon, path]

-- The combined verifier passes the original edges, terminals and the decreased budget to V.
example (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (r : List Bool → Bool)
    (w : List Bool) (hr : r (delimit (bitEncode path) ++ bitEncode (cuts 3 [[0], [3]])) = true)
    (hw : w.length ≤ p.eval (bitEncode (toEdgeBudget path)).length) :
    verify p V r (bitEncode path, delimit (bitEncode (cuts 3 [[0], [3]])) ++ w) =
      V (bitEncode (toEdgeBudget path), w) := by
  have h : parent (bitEncode path) (bitEncode (cuts 3 [[0], [3]])) =
      bitEncode (toEdgeBudget path) := by decide +kernel
  simp only [verify, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit, bitDecode_bitEncode,
    Option.isSome_some, hr, h, hw, decide_true, Bool.true_and]

example : steinerTreeChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeChordalBipartiteDec, h]

example (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (r : List Bool → Bool) :
    verify p V r (bitEncode path, delimit [] ++ []) = false := by
  have h : bitDecode (α := Cert) [] = none := rfl
  simp only [verify, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    h, Option.isSome_none, Bool.false_and, Bool.and_false]

example : steinerTreeChordalBipartiteDec ∈ Cslib.Complexity.NP :=
  steinerTreeChordalBipartite_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP
