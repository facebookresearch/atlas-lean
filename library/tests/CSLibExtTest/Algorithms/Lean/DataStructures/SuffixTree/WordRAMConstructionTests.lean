/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree.WordRAMConstruction
public import Mathlib.Data.Char
public meta import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree.WordRAMConstruction
public meta import Mathlib.Data.Char

/-!
# Tests for the word-RAM construction of the suffix tree

The program runs on concrete texts, and the trees read back from its final memory are compared with
the Cartesian trees of the LCP arrays. The execution function is not exposed, so the runs are
checked by evaluation with `#guard`.
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTree.WordRAMConstructionTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.SuffixTree Cslib.Computability.Machines.WordRAM

/-- The initial state of a machine with 200 cells of 8 bits on the input for a text. -/
abbrev start (T : List Char) : State 8 200 where
  pc := 0
  reg := fun _ => 0
  mem := fun a => if h : a.val < 2 * T.length then wordRAMInput T 8 ⟨a.val, h⟩ else 0

/-- The number of steps after which the program halts, searched up to the proved bound. -/
def steps (T : List Char) : Option ℕ :=
  (List.range (33 * T.length + 1)).find? fun t => (runExact buildProgram t (start T)).isSome

/-- The tree at an address of the final memory, read with bounded recursion and flattened: a leaf
gives `[1, i]`, a node gives `0`, its letter depth and its children between brackets `2` and `3`. -/
def readTree (n : ℕ) (M : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v =>
    if v ≤ n then [1, M v] else
      [0, M v, 2] ++ readSiblings fuel (M (3 * n + v)) ++ [3]
where
  readSiblings : ℕ → ℕ → List ℕ
    | 0, _ => []
    | fuel + 1, v =>
      if v = 0 then [] else readTree n M fuel v ++ readSiblings fuel (M (2 * n + v))

/-- The same flattening of a multiway tree. -/
def flatten : CartesianTree.MultiwayTree ℕ ℕ → List ℕ
  | .leaf i => [1, i]
  | .node m cs => [0, m, 2] ++ cs.flatMap flatten ++ [3]

/-- The flattened tree in the final memory. -/
def built (T : List Char) : Option (List ℕ) := do
  let t ← steps T
  let s ← runExact buildProgram t (start T)
  return readTree T.length (wordAt s.mem) 100 (2 * T.length)

/-- The flattened Cartesian tree of the LCP array with all minima. -/
def expected (T : List Char) : List ℕ :=
  flatten (CartesianTree.buildAllMinima (SuffixArray.lcpArray T) (SuffixArray.suffixArray T))

#guard built "banana$".toList = some (expected "banana$".toList)
#guard expected "banana$".toList =
  [0, 0, 2, 1, 6, 0, 1, 2, 1, 5, 0, 3, 2, 1, 3, 1, 1, 3, 3, 1, 0, 0, 2, 2, 1, 4, 1, 2, 3, 3]
#guard ["ab$", "aaaaa$", "mississippi$", "abcabcabc$", "zyxw$", "abababab$"].all fun s =>
  built s.toList = some (expected s.toList)

-- The one-letter text: the root at letter depth `0` with the leaf `0`.
#guard built ['$'] = some [0, 0, 2, 1, 0, 3]

-- The exact number of steps on `banana$` stays below the bound `33 * 7 = 231`.
#guard steps "banana$".toList = some 177

-- A machine with `3 m` cells of `log₂ m + 3` bits meets the hypotheses, and its word width is
-- logarithmic.
example : FineGrainedWidth fun m => Nat.log2 m + 3 := by
  rw [fineGrainedWidth_iff]
  refine ⟨4, 2, fun n hn => ?_⟩
  have : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
  omega

example : ∃ (t : ℕ) (s : State _ _) (tree : RadixTrie ℕ ℕ),
    t ≤ 33 * 7 ∧
    RunsIn buildProgram (fun m => Nat.log2 m + 3) (fun m => 3 * m) (n := 2 * 7)
      (wordRAMInput [2, 1, 3, 1, 3, 1, 0] _) t s ∧
    StoresEdge [2, 1, 3, 1, 3, 1, 0] (wordAt s.mem) 0 (2 * 7) ([], tree) ∧
    IsSuffixTree [2, 1, 3, 1, 3, 1, 0] tree := by
  obtain ⟨t, s, tree, h1, h2, h3, h4, -⟩ := runsIn_buildProgram (w := fun m => Nat.log2 m + 3)
    (S := fun m => 3 * m) (fun m => ⟨le_rfl, by
      have : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
      have : 2 ^ (Nat.log2 m + 3) = 2 ^ (Nat.log2 m + 1) * 2 ^ 2 := by rw [← Nat.pow_add]
      omega⟩) (T := [2, 1, 3, 1, 3, 1, 0]) (x := [2, 1, 3, 1, 3, 1]) (a := 0) rfl (by simp)
  exact ⟨t, s, tree, h1, h2, h3, h4⟩

end CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTree.WordRAMConstructionTests
