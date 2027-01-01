/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.Radix
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Function.Iterate

/-!
# DC3 suffix-array construction

For a text over a linearly ordered alphabet, separate the one sort of its tagged letters from
processing their order on a word RAM. The DC3 specification records intermediate arrays so that
one can require a program to visit the recursive subproblems, not just return the same answer.
The list operations specify array contents; their Lean evaluation time is not a RAM cost.

Source: ATLAS, *Suffix-array construction by the DC3 algorithm* (proof sketch). The encoding
of the sort result and the choice of observable arrays are conventions here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixArray.DC3

open Cslib.Computability.Machines.WordRAM

universe u

/-- **Sorting the letters of a text.** For a text `text` over a linearly ordered alphabet,
a sort result is any permutation of its letters tagged with their zero-based positions, in
nondecreasing letter order. Equal letters may occur in any order of their tags. -/
def LetterOrder {α : Type u} [ord : LinearOrder α] (text : List α) :=
  {xs : List (α × ℕ) // xs.Perm text.zipIdx ∧ xs.Pairwise (fun a b => a.1 ≤ b.1)}

/-- For every text over a linearly ordered alphabet, merge sorting its tagged letters by
letter gives one possible sort result. This witness does not fix the cost of letter sorting. -/
def sortLetters {α : Type u} [ord : LinearOrder α] (text : List α) : LetterOrder text := by
  let r : α × ℕ → α × ℕ → Prop := fun a b => a.1 ≤ b.1
  haveI total : Std.Total r := ⟨fun a b => le_total a.1 b.1⟩
  haveI trans : IsTrans (α × ℕ) r := ⟨fun _ _ _ => le_trans⟩
  exact ⟨_, List.mergeSort_perm _ _, List.pairwise_mergeSort' r text.zipIdx⟩

/-- **Input after the letter sort.** For a text over a linearly ordered alphabet and a timed
sort of its tagged letters, emit the length, then the sorted tags, then one bit per tag: one
at the start of each run of equal letters and zero elsewhere. Charge the supplied sort time
once, one write for the length and, per letter, a tag, a run-start test and two output writes. -/
def letterInput {α : Type u} [ord : LinearOrder α] {text : List α}
    (sorted : TimeM ℕ (LetterOrder text)) : TimeM ℕ (List ℕ) :=
  let xs := sorted.ret.val
  let prev := none :: xs.map (fun p => some p.1)
  let flags := xs.zipWith (fun p a => if a = some p.1 then 0 else 1) prev
  ⟨text.length :: (xs.map Prod.snd ++ flags), sorted.time + 1 + 4 * xs.length⟩

/-- **Numbering runs by position.** For keys with decidable equality, a natural table size
and a list of key-position pairs, number consecutive equal-key runs from one. Return the table
of run numbers and the number of runs. Ignore positions outside the table, leave missing
positions at zero and keep the last write at a repeated position. -/
def rankTable {α : Type u} [eq : DecidableEq α] (size : ℕ) (xs : List (α × ℕ)) : Array ℕ × ℕ :=
  let runs := xs.splitBy (fun a b => decide (a.1 = b.1))
  let table := (runs.zipIdx 1).foldl (fun acc run =>
    run.1.foldl (fun a p => a.setIfInBounds p.2 run.2) acc) (Array.replicate size 0)
  (table, runs.length)

/-- **DC3 sample in reduced-text order.** For a natural length `n`, take the positions below
`n` congruent to one modulo three in increasing order, append `n` if it is congruent to one,
then take the positions below `n` congruent to two in increasing order. -/
def sample (n : ℕ) : List ℕ :=
  ((List.range ((n + 2) / 3)).map fun i => 3 * i + 1) ++
    ((List.range (n / 3)).map fun i => 3 * i + 2)

/-- **DC3 reduction.** For a list of `n` natural numbers, radix-sort the sample by triples
of letters read modulo `n + 2` and padded with zeros. Number runs of equal triples from one.
Return the radix order, the run numbers in the original sample order and the number of runs.

Source: ATLAS, *Suffix-array construction by the DC3 algorithm* (proof sketch). -/
def reduce (text : List ℕ) : List ℕ × List ℕ × ℕ :=
  let n := text.length
  let a := text.toArray
  let letter := fun i => Fin.ofNat (n + 2) (a.getD i 0)
  let triple := fun i => #v[letter i, letter (i + 1), letter (i + 2)]
  let positions := sample n
  let triples := (TimeM.radixSort triple positions.toArray (by omega)).ret.toList
  let names := rankTable (n + 1) (triples.map fun i => (triple i, i))
  (triples, positions.map (fun i => names.1.getD i 0), names.2)

/-- For a list of more than two natural numbers, the reduced text is shorter. -/
theorem length_reduce_lt (text : List ℕ) (h : 2 < text.length) :
    (reduce text).2.1.length < text.length := by
  simp only [reduce, sample, List.length_map, List.length_append, List.length_range]
  omega

/-- **DC3 merge.** For a list of `n` natural numbers and a list of natural positions, rank
the positions from one (last occurrence wins, missing or out of range gives zero). Radix-sort
the multiples of three below `n` by letter and next rank. Return their order and the merge
with the supplied list. Compare a supplied position congruent to one modulo three by one letter
then the next rank, others by two letters then the following rank. Read past the text as zero
and reduce digits modulo `n + 2`.

Source: ATLAS, *Suffix-array construction by the DC3 algorithm* (proof sketch). -/
def merge (text positions : List ℕ) : List ℕ × List ℕ :=
  let n := text.length
  let a := text.toArray
  let letter := fun i => Fin.ofNat (n + 2) (a.getD i 0)
  let ranks := (positions.zipIdx 1).foldl (fun r p => r.setIfInBounds p.1 p.2) (Array.replicate n 0)
  let rank := fun i => Fin.ofNat (n + 2) (ranks.getD i 0)
  let pair := fun i => #v[letter i, rank (i + 1)]
  let long := fun i => #v[letter i, letter (i + 1), rank (i + 2)]
  let rest := (List.range ((n + 2) / 3)).map (3 * ·)
  let others := (TimeM.radixSort pair rest.toArray (by omega)).ret.toList
  let merged := positions.merge others fun i j =>
    if i % 3 = 1 then decide (pair i ≤ pair j) else decide (long i ≤ long j)
  (others, merged)

/-- **DC3 on integer names.** For a list of `n` natural numbers, read letters modulo `n + 2`
with zeros beyond the end. The intended inputs are positive ranks at most `n`. Radix-sort the
sample by triples. In sample order, form the list of one-based triple names. Use triple order
if `n ≤ 2` or all names differ; otherwise recurse on the names and translate the returned
indices back to positions (default zero). Discard the dummy before assigning one-based sample
ranks, with rank zero for absent positions. Radix-sort the multiples of three below `n` by
letter and next rank. Merge with the sample, comparing one letter then a rank for a sample
position congruent to one, two letters then a rank otherwise, all digits modulo `n + 2`.

Return the merge and a sequence of arrays: input, triple order, reduced text, recursive arrays
if any, retained sample order, order of multiples of three and merge.

Source: ATLAS, *Suffix-array construction by the DC3 algorithm* (proof sketch). -/
def build (text : List ℕ) : List ℕ × List (List ℕ) :=
  let part := reduce text
  let reduced := part.2.1
  let ordered := if text.length ≤ 2 ∨ part.2.2 = reduced.length then (part.1, []) else
    let sub := build reduced
    let pos := (sample text.length).toArray
    (sub.1.map (fun j => pos.getD j 0), sub.2)
  let kept := ordered.1.filter (· < text.length)
  let result := merge text kept
  (result.2, [text, part.1, reduced] ++ ordered.2 ++ [kept, result.1, result.2])
termination_by text.length
decreasing_by exact length_reduce_lt text (by omega)

/-- A list of natural numbers occupies consecutive cells starting at `base` in a word-RAM
state of width `w` and size `S` if each entry has an in-bounds address and equals the unsigned
value there. An empty list makes no demands on `base`. -/
def Stores {w S : ℕ} (s : State w S) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ i : Fin xs.length, ∃ h : base + i.val < S, (s.mem ⟨base + i.val, h⟩).toNat = xs.get i

/-- **Array checkpoints in a word-RAM run.** For a program, width and memory-size functions,
natural input words, a step count, a final state and a list of arrays, require that the input
fits without truncation and that `RunsIn` holds at that exact count and state. In particular,
$m ≤ S(m) ≤ 2^{w(m)}$ for every input length $m$. At strictly increasing times from zero
through the halt, each successive array must appear contiguously somewhere in memory. Both
the halt and the observations start with the input in the first cells and all other cells,
registers and the program counter zero. -/
def RunsWith (program : List Instruction) (w S : ℕ → ℕ) (input : List ℕ) (steps : ℕ)
    (final : State (w input.length) (S input.length)) (arrays : List (List ℕ)) : Prop :=
  let word := fun i => BitVec.ofNat (w input.length) (input.get i)
  let start : State (w input.length) (S input.length) :=
    { pc := 0, reg := fun _ => 0, mem := fun i => if h : i.val < input.length then
        word ⟨i.val, h⟩ else 0 }
  let advance := fun s : Option (State (w input.length) (S input.length)) => do
    let current ← s
    let instr ← program[current.pc]?
    step instr current
  (∀ x ∈ input, x < 2 ^ w input.length) ∧ RunsIn program w S word steps final ∧
    ∃ time : Fin arrays.length → Fin (steps + 1), StrictMono time ∧
      ∀ i, ∃ s base, advance^[(time i).val] (some start) = some s ∧ Stores s base (arrays.get i)

end Cslib.Algorithms.Lean.SuffixArray.DC3
