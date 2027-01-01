/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import CSLibExt.Algorithms.Lean.DataStructures.SuffixTrieOnline
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTrieOnline

/-!
# Tests for the online construction of the suffix trie

The text is `aba`, written `[0, 1, 0]` over two letters. Its suffix trie has six states, created in
the order: empty, `a`, `ab`, `b`, `aba`, `ba`. The word-RAM program is executed on it.
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTrieOnline

open Cslib.Algorithms.Lean.SuffixTrie Cslib.Algorithms.Lean.SuffixTrie.Online
open Cslib.Computability.Machines

/-- The text `aba`. -/
private meta def text : List (Fin 2) := [0, 1, 0]

-- The states in creation order.
example : creationOrder ([0, 1, 0] : List (Fin 2)) =
    [[], [0], [0, 1], [1], [0, 1, 0], [1, 0]] := by decide

-- A phase that ends at the auxiliary state creates a state for every suffix.
example : newLabels ([0] : List (Fin 2)) 1 = [[0, 1], [1]] := by decide

-- A phase that ends at an existing arc creates nothing from that suffix on.
example : newLabels ([0, 1] : List (Fin 2)) 0 = [[0, 1, 0], [1, 0]] := by decide

/-- The memory after the program has halted after exactly `t` instructions on `text`, for `S` cells
of eight bits, or no result if it does not halt after `t` instructions. -/
private meta def finalMemory (S t : ℕ) : Option (List ℕ) :=
  (WordRAM.runExact (onlineProgram 2) t (initialState S (inputWords text 8))).map fun s =>
    (List.finRange S).map fun a => (s.mem a).toNat

-- The program halts after exactly `10 * 6 + 18 * 3 + 4` instructions, in 28 cells: the input,
-- whose first cell ends up with the address of `aba`, then the blocks (link, mark, arcs) of the
-- six states in creation order.
#guard finalMemory 28 118 = some
  [20, 0, 1, 0,
    0, 1, 8, 16,
    4, 1, 0, 12,
    16, 0, 20, 0,
    4, 0, 24, 0,
    24, 1, 0, 0,
    8, 1, 0, 0]
#guard finalMemory 28 117 = none
#guard finalMemory 28 119 = none

-- With 25 cells the mark of the last state does not fit, and the run fails.
#guard finalMemory 25 118 = none

/-- The input words of `text`, except that the cell of the last letter holds `77`. -/
private meta def corrupted (i : Fin (text.length + 1)) : BitVec 8 :=
  if i.val = 3 then 77 else inputWords text 8 i

-- The prefix `ab`, with its four states, is stored after `10 * 4 + 14 * 2` instructions, whatever
-- the cell of the third letter holds; the cells after the four blocks are zero.
#guard ((runFor (onlineProgram 2) 68 (initialState 28 corrupted)).map fun s =>
    (List.finRange 28).map fun a => (s.mem a).toNat) = some
  [12, 0, 1, 77,
    0, 0, 8, 16,
    4, 0, 0, 12,
    16, 0, 0, 0,
    4, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

-- The empty text over the empty alphabet: only the root is stored and marked.
#guard ((WordRAM.runExact (onlineProgram 0) 14
    (initialState 3 (inputWords ([] : List (Fin 0)) 2))).map fun s =>
      (List.finRange 3).map fun a => (s.mem a).toNat) = some [0, 0, 1]

private theorem card_state : Nat.card (State ([0, 1, 0] : List (Fin 2))) = 6 := by
  rw [← length_creationOrder]
  decide

-- The theorem gives the same running time, for every admissible width and memory size.
example (w S : ℕ → ℕ) (h : Fits ([0, 1, 0] : List (Fin 2)) w S) :
    ∃ s, WordRAM.RunsIn (onlineProgram 2) w S (inputWords ([0, 1, 0] : List (Fin 2)) (w 4)) 118 s ∧
      StoresTrie [0, 1, 0] 3 s.mem (trieAddress 3 ([0, 1, 0] : List (Fin 2))) := by
  obtain ⟨s, hs, hT, -⟩ := (suffixTrie_online_output_sensitive 2).2.1 [0, 1, 0] w S h
  rw [card_state] at hs
  exact ⟨s, hs, hT⟩

-- Admissible sizes exist, with words of logarithmic width.
example : ∃ w S : ℕ → ℕ, WordRAM.FineGrainedWidth w ∧ Fits ([0, 1, 0] : List (Fin 2)) w S :=
  let ⟨w, S, hw, h⟩ := exists_fineGrainedWidth_fits 2
  ⟨w, S, hw, h _⟩

-- No program can write this trie in fewer than five instructions.
example {w S t : ℕ} {program : List WordRAM.Instruction} {s : WordRAM.State w S}
    {addr : State ([0, 1, 0] : List (Fin 2)) → ℕ}
    (hrun : runFor program t (initialState S (inputWords ([0, 1, 0] : List (Fin 2)) w)) = some s)
    (h : StoresTrie [0, 1, 0] 3 s.mem addr) : 5 ≤ t := by
  have := card_state_le_of_storesTrie hrun h
  rw [card_state] at this
  omega

end CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTrieOnline
