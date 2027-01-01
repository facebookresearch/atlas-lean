/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Upper hull chains.** `IsUpperHull ps H` says the list `H` is the upper hull chain of
the finite point set `ps`: `H` runs from the leftmost to the rightmost point of `ps` through
input points with strictly increasing $x$-coordinates, every point of `ps` lies on or below the
line through each edge, turns are strict right turns, its vertices are hull vertices, and every
hull vertex on or above the line through the endpoints is one of them. -/
def IsUpperHull (ps H : List (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ × ℝ,
    H.head? = some a ∧ H.getLast? = some b ∧
    a ∈ ps ∧ b ∈ ps ∧
    (∀ p ∈ ps, a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ v ∈ H, v ∈ ps) ∧
    H.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ u v, (u, v) ∈ H.zip H.tail → ∀ p ∈ ps, planarTurn u v p ≤ 0) ∧
    (∀ (i : ℕ) (h : i + 2 < H.length), planarTurn H[i] H[i + 1] H[i + 2] < 0) ∧
    (∀ v ∈ H, v ∈ planarHullVertices ps.toFinset) ∧
    (∀ v ∈ planarHullVertices ps.toFinset, 0 ≤ planarTurn a b v → v ∈ H)

/-- **Brute-force upper hull.** Returns a list and a count of orientation tests. The empty list
and lists of one or two points are returned unchanged, with count $0$. For three points
$a, b, c$, in this order, it performs one orientation test and returns $[a, b, c]$ if
`planarTurn a b c < 0` (for $x$-sorted input: if $b$ lies strictly above the chord $ac$) and
$[a, c]$ otherwise, with count $1$. Lists of four or more points return the empty list with
count $0$; the recursion calls it only on at most three points. -/
noncomputable def bruteUpperHull : List (ℝ × ℝ) → List (ℝ × ℝ) × ℕ
  | [] => ([], 0)
  | [a] => ([a], 0)
  | [a, b] => ([a, b], 0)
  | [a, b, c] => if planarTurn a b c < 0 then ([a, b, c], 1) else ([a, c], 1)
  | _ => ([], 0)

/-- **Rightward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
advance `j` while `planarTurn p' p'' q'' ≥ 0` for the successor $q''$ of $p'' = Hr[j]$, where
$p' = Hl[i]$. Returns the final indices and the number of orientation tests performed. The fuel
argument bounds the number of steps. -/
noncomputable def tangentAdvance (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, Hr[j + 1]? with
    | some p', some p'', some q'' =>
      if planarTurn p' p'' q'' < 0 then (i, j, 1)
      else let (i', j', t) := tangentAdvance Hl Hr i (j + 1) fuel; (i', j', t + 1)
    | _, _, _ => (i, j, 0)

/-- **Leftward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
retreat `i` while `planarTurn p'' p' q' ≤ 0` for the predecessor $q'$ of $p' = Hl[i]$, where
$p'' = Hr[j]$. Returns the final indices and the number of orientation tests performed. The fuel
argument bounds the number of steps. -/
noncomputable def tangentRetreat (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, i with
    | some p', some p'', i' + 1 =>
      match Hl[i']? with
      | some q' =>
        if 0 < planarTurn p'' p' q' then (i, j, 1)
        else let (i'', j', t) := tangentRetreat Hl Hr i' j fuel; (i'', j', t + 1)
      | none => (i, j, 0)
    | _, _, _ => (i, j, 0)

/-- **Upper-tangent loop.** With no fuel left, return the indices `i` and `j` unchanged and the
count $0$. Otherwise run the rightward walk from `i` and `j` (with fuel `Hr.length + 1`) and then
the leftward walk (with fuel `Hl.length + 1`); stop if neither index moved, and otherwise repeat
from the new indices with one less fuel. Returns the final indices and the total number of
orientation tests. From arbitrary start indices, or with too little fuel, the final indices need
not give an upper tangent; `divideAndConquerUpperHull` states the tangent property only for upper
hull chains of $x$-separated point sets with distinct $x$-coordinates and no three points on a
line, from the start indices and fuel that `upperTangent` uses. -/
noncomputable def upperTangentAux (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    let (i1, j1, t1) := tangentAdvance Hl Hr i j (Hr.length + 1)
    let (i2, j2, t2) := tangentRetreat Hl Hr i1 j1 (Hl.length + 1)
    if i2 = i ∧ j2 = j then (i2, j2, t1 + t2)
    else let (i3, j3, t3) := upperTangentAux Hl Hr i2 j2 fuel; (i3, j3, t1 + t2 + t3)

/-- **Upper tangent.** Run the tangent loop on `Hl` and `Hr` from the last index of `Hl` and
index $0$ of `Hr`, with fuel `Hl.length + Hr.length + 1`. For upper hull chains `Hl` of a left
point set and `Hr` of a right one, these indices are the rightmost vertex of `Hl` and the leftmost
vertex of `Hr`. Returns the final indices and the number of orientation tests performed. -/
noncomputable def upperTangent (Hl Hr : List (ℝ × ℝ)) : ℕ × ℕ × ℕ :=
  upperTangentAux Hl Hr (Hl.length - 1) 0 (Hl.length + Hr.length + 1)

/-- **Merging upper hulls.** With `(i, j, t) := upperTangent Hl Hr`, return the vertices of `Hl`
up to index `i` followed by the vertices of `Hr` from index `j`, that is
`Hl.take (i + 1) ++ Hr.drop j`, together with `t`, the number of orientation tests of the tangent
search. -/
noncomputable def mergeUpperHulls (Hl Hr : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  let (i, j, t) := upperTangent Hl Hr
  (Hl.take (i + 1) ++ Hr.drop j, t)

/-- **Divide-and-conquer recursion.** On at most three points use brute force; otherwise split
the input after its first $\lfloor n/2 \rfloor$ points, recurse on both halves, and merge the two
returned chains. Returns the merged chain and the total number of orientation tests; splitting is
free in the orientation-test count (the running-time model charges it in `dcUpperHullRecTime`).
`dcUpperHull` calls it on the input sorted by $x$-coordinate. -/
noncomputable def dcUpperHullRec (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  if _h : ps.length ≤ 3 then bruteUpperHull ps
  else
    let L := ps.take (ps.length / 2)
    let R := ps.drop (ps.length / 2)
    let (Hl, tl) := dcUpperHullRec L
    let (Hr, tr) := dcUpperHullRec R
    let (H, tm) := mergeUpperHulls Hl Hr
    (H, tl + tr + tm)
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- **Divide-and-conquer upper-hull algorithm.** Sort the input points by $x$-coordinate and
return the result of `dcUpperHullRec` on the sorted list: a chain and the number of orientation
tests performed; sorting is free in the orientation-test count (the running-time model charges
it in `dcUpperHullTime`). `divideAndConquerUpperHull` states that the chain is an upper hull chain
of the input only for a nonempty input with distinct $x$-coordinates and no three points on a
line. -/
noncomputable def dcUpperHull (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  dcUpperHullRec (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

/-- **Cost of sorting.** The running-time model charges `n * Nat.clog 2 n` units, that is
$n \lceil \log_2 n \rceil$, to sort `n` points by $x$-coordinate. This is the model's sorting
charge, not an exact comparison count. -/
def sortTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length * Nat.clog 2 ps.length

/-- **Brute-force running time.** The base case pays one unit per point and one unit per
orientation test it performs. -/
noncomputable def bruteUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length + (bruteUpperHull ps).2

/-- **Merge running time.** With `t` the number of orientation tests of the tangent search, the
model charges `Hl.length + Hr.length + t` plus the length of the merged chain: one unit per vertex
of the two hulls, one unit per orientation test and one unit per vertex of the rebuilt merged
chain. -/
noncomputable def mergeUpperHullsTime (Hl Hr : List (ℝ × ℝ)) : ℕ :=
  let (_, _, t) := upperTangent Hl Hr
  (Hl.length + Hr.length) + t + (mergeUpperHulls Hl Hr).1.length

/-- **Recursion running time.** On at most three points, the brute-force running time.
Otherwise $n$ for the split, plus the recursion running times of the two halves, plus the merge
running time of the two chains that `dcUpperHullRec` returns for them. -/
noncomputable def dcUpperHullRecTime (ps : List (ℝ × ℝ)) : ℕ :=
  if _h : ps.length ≤ 3 then bruteUpperHullTime ps
  else
    let L := ps.take (ps.length / 2)
    let R := ps.drop (ps.length / 2)
    let (Hl, _) := dcUpperHullRec L
    let (Hr, _) := dcUpperHullRec R
    ps.length + dcUpperHullRecTime L + dcUpperHullRecTime R + mergeUpperHullsTime Hl Hr
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- **Total running time.** The cost of sorting plus the recursion running time of the list
sorted by $x$-coordinate. -/
noncomputable def dcUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  sortTime ps + dcUpperHullRecTime (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

end Cslib.Algorithms.Lean.Geometry
