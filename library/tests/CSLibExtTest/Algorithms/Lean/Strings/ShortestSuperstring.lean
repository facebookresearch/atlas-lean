/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Strings.ShortestSuperstring
meta import CSLibExt.Algorithms.Lean.Strings.ShortestSuperstring

/-! Tests of the global optimum, a strictly suboptimal greedy choice, containment,
directed overlap, tied paths, and the difference between a path and a cycle. -/

namespace Cslib.Algorithms.Lean.ShortestSuperstring.Tests

open Cslib.Bioinformatics.Assembly.StringOverlap
open Cslib.Bioinformatics.Assembly.SuperstringRepeats

-- Write a = 0 and b = 1. The three constraints are aba, babb, bbab.
private def x : List ℕ := [0,1,0]
private def y : List ℕ := [1,0,1,1]
private def z : List ℕ := [1,1,0,1]
private def input := [x,y,z]
private def path := [z,x,y]

private theorem survivors : reduced input = input := by decide
private theorem pathPerm : path.Perm (reduced input) := by rw [survivors]; decide
private theorem pathBest (l : List (List ℕ)) (p : l.Perm (reduced input)) :
    score l ≤ score path := by
  rw [survivors] at p
  have bound : ∀ q ∈ input.permutations', score q ≤ score path := by decide
  exact bound l (List.mem_permutations'.mpr p)

-- This lower bound applies to *all* possible superstrings, not just the six fold outputs.
example : IsShortestCommonSuperstring input.toFinset [1,1,0,1,0,1,1] ∧
    ∀ w, IsCommonSuperstring input.toFinset w → 7 ≤ w.length := by
  have cert := shortest_of_best pathPerm pathBest
  have eq : spell path = [1,1,0,1,0,1,1] := by decide
  rw [eq] at cert
  exact ⟨cert,cert.2⟩

-- The unique best first pair (bbab,babb) saves 3, but neither possible continuation
-- makes a seven-letter word. The optimal full path uses two overlaps of length 2.
example : overlap z y = 3 ∧
    (∀ a ∈ input, ∀ b ∈ input, a ≠ b → (a,b) ≠ (z,y) → overlap a b ≤ 2) ∧
    (merge (merge z y) x).length = 8 ∧ (merge x (merge z y)).length = 8 ∧ score path = 4 := by
  decide

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  let ans := shortest input
  require (ans.length == 7 && decide (IsCommonSuperstring input.toFinset ans)) "global optimum"
  require (score (bestOrder input) == 4 && mergeAll (bestOrder input) == ans) "public merge fold"
  require (shortest [([0] : List ℕ),[1,0,2],[0],[]] == [1,0,2]) "interior containment and copies"
  require (shortest ([] : List (List ℕ)) == []) "empty instance"
  require (shortest [([] : List ℕ),[]] == []) "only empty words"
  require (shortest [([2,3] : List ℕ),[2,3]] == [2,3]) "singleton survivor"
  require (score [([0,1] : List ℕ),[1,0]] == 1 && (shortest [[0,1],[1,0]]).length == 3)
    "no wraparound; opposite orders tie"
  require (score [([0,1] : List ℕ),[1,2]] == 1 && score [[1,2],[0,1]] == 0) "directed overlap"
  require ((shortest [[0,1],[2,3]] : List ℕ).length == 4) "disjoint words"

#eval check

end Cslib.Algorithms.Lean.ShortestSuperstring.Tests
