/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Correctness
public meta import CSLibExt.Algorithms.Lean.Graph.Blossom.Defs

/-!
# Edmonds' blossom algorithm: tests

Executed fixtures: each run checks that `maxMatching` on the renumbered edge list returns a list
of pairwise vertex-disjoint edges of that list whose size equals a brute-force maximum over all
sublists of the edge list, and that `matchingAlgo` agrees with the brute-force answer for every
target $K$ up to one more than the maximum. It throws otherwise. The fixtures include graphs that
need blossoms (odd cycles with pendant edges, the Petersen graph, nested blossoms), duplicated
and reversed edges, malformed inputs, and a huge vertex count with few edges.
Closed checks: the correctness theorems applied to fixtures.
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.Blossom

-- Two edges share no vertex.
private def disjB (e f : ℕ × ℕ) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

-- Brute force: the largest set of pairwise disjoint entries of a list, over all sublists.
private def bruteMax : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | e :: l, chosen =>
    let skip := bruteMax l chosen
    if e.1 != e.2 && chosen.all (disjB e) then max skip (bruteMax l (e :: chosen) + 1) else skip

-- The answer of the matching problem by brute force.
private def bruteAlgo (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) : Bool :=
  wellFormed n E && decide (K ≤ bruteMax E [])

-- A list of pairwise disjoint edges of `E`.
private def validMatching (E M : List (ℕ × ℕ)) : Bool :=
  (M.all fun e => e.1 != e.2 && hasEdge E e.1 e.2) &&
    (List.range M.length).all fun i => (List.range M.length).all fun j =>
      i == j || disjB (M.getD i (0, 0)) (M.getD j (0, 0))

private def check (name : String) (n : ℕ) (E : List (ℕ × ℕ)) : IO Unit := do
  let best := bruteMax E []
  if wellFormed n E then
    let V := vertexList E
    let M := maxMatching V.length (relabel V E)
    unless validMatching (relabel V E) M do
      throw (IO.userError s!"{name}: not a matching: {M}")
    unless M.length == best do
      throw (IO.userError s!"{name}: size {M.length}, expected {best}")
  for K in List.range (best + 2) do
    unless matchingAlgo (n, E, K) == bruteAlgo n E K do
      throw (IO.userError s!"{name}: matchingAlgo differs for K = {K}")
  IO.println s!"{name}: maximum {best}"

-- Pseudo-random edge lists.
private def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

private def randomEdges (n m s : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).foldl (fun (acc : List (ℕ × ℕ) × ℕ) _ =>
    let s1 := lcg acc.2
    let s2 := lcg s1
    let u := (s1 / 65536) % n
    let v := (s2 / 65536) % n
    (if u = v then acc.1 else acc.1 ++ [(u, v)], s2)) ([], s)).1

#eval check "triangle with two pendants" 5 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]
#eval check "pentagon with a pendant" 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (2, 5)]
#eval check "Petersen graph" 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6),
  (2, 7), (3, 8), (4, 9), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]
#eval check "nested blossoms" 11 [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 0), (1, 5),
  (5, 6), (6, 7), (7, 8), (8, 5), (8, 9), (3, 10)]
#eval check "two triangles joined by a path" 8 [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4),
  (4, 5), (5, 6), (6, 7), (7, 5)]
#eval check "complete graph on five vertices" 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
  (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
#eval check "duplicated and reversed edges" 3 [(0, 1), (1, 0), (0, 1), (1, 2)]
#eval check "no edges" 4 []
#eval check "empty vertex set" 0 []
#eval check "loop: malformed" 3 [(0, 1), (2, 2)]
#eval check "endpoint too large: malformed" 3 [(0, 1), (1, 3)]
#eval check "huge vertex count" (2 ^ 100) [(0, 2 ^ 99), (5, 7), (7, 2 ^ 99)]
#eval do
  for i in List.range 150 do
    let n := 3 + i % 9
    check s!"random {i}" n (randomEdges n (2 + (i * 7) % 14) (7 + 31 * i))

/-! ### Closed checks -/

-- The triangle with two pendants has a maximum matching with two edges.
example : IsMaximum [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]
    (maxMatching 5 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]) :=
  isMaximum_maxMatching (by decide) (by decide)

-- The decision procedure is the matching problem.
open Classical in
example (i : ℕ × List (ℕ × ℕ) × ℕ) :
    matchingAlgo i = decide (
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
      ∃ matching : List (ℕ × ℕ), matching.Sublist i.2.1 ∧ matching.Nodup ∧
        matching.length ≥ i.2.2 ∧
        ∀ e₁ ∈ matching, ∀ e₂ ∈ matching, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :=
  matchingAlgo_eq i

end Cslib.Algorithms.Lean.Blossom
