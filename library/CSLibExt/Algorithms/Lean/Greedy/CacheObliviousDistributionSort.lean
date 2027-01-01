/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Data.List.Forall2
public import MathlibExt.Data.Nat.CeilSqrt

/-!
# Distribution sort on a RAM

The ATLAS page *Cache-oblivious distribution sort* describes two rounds of recursive sorts
with a recursive distribution between them. Here a fixed labelling of program counters makes
that call tree observable. Each leaf of the distribution tree transfers one key from the head
of a run to a bucket. `SortCall` supplies sorted runs; `Distribute` itself does not require
sortedness. Overflow requires a median and a balanced partition. The observations add no cost,
but all instructions, including setup, selection and copying, are part of the execution.

Keys are natural-number words and may repeat. For a call above a fixed cutoff, both the run
count and the run lengths round the square root of its size up or down. The bucket limit for
`n` keys is `⌊2√n⌋`. At or below the cutoff the program sorts without labelled subcalls.
The labels, rounding and calling convention are specifications here.

## References

* [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
  (§5, algorithm, Lemmas 9 and 10 and Theorem 11)][frigo1999cacheoblivious] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.IdealCache.DistributionSort

open Cslib.Decidability
open MathlibExt.Data.Nat (ceilSqrt)

/-- A contiguous array of natural-number keys, described by its first word address and contents.
The array can be empty and equal keys occupy separate words. -/
structure Block where
  /-- Address of the first key, or the next insertion address for an empty array. -/
  base : ℕ
  /-- Keys in address order. -/
  keys : List ℕ

/-- Word addresses of a block in order, starting at its base, with one address per key. -/
def Block.addresses (b : Block) : List ℕ := List.range' b.base b.keys.length

/-- The same array with its keys in nondecreasing order, retaining duplicates. `mergeSort`
specifies the unique output, not the instructions used to obtain it. -/
def Block.sorted (b : Block) : Block := { b with keys := b.keys.mergeSort }

/-- The blocks occupy pairwise disjoint word ranges in RAM state `s`, and the words in each
range are precisely that block's keys in order. Empty ranges occupy no words. -/
def Layout (s : RAMState) (blocks : List Block) : Prop :=
  (blocks.flatMap Block.addresses).Nodup ∧ ∀ b ∈ blocks, b.addresses.map s.regs = b.keys

/-- A partition of `a` into contiguous subarrays in address order, with both the number of
subarrays and each length between the floor and ceiling of the square root of the key count.
Thus a square number of keys gives equal lengths, and the empty block has no parts. -/
def SquarePartition (a : Block) (parts : List Block) : Prop :=
  let n := a.keys.length
  parts.flatMap Block.addresses = a.addresses ∧ parts.flatMap Block.keys = a.keys ∧
    n.sqrt ≤ parts.length ∧ parts.length ≤ ceilSqrt n ∧
    ∀ b ∈ parts, n.sqrt ≤ b.keys.length ∧ b.keys.length ≤ ceilSqrt n

/-- Each bucket holds at most `limit` keys and every key in an earlier bucket is at most
every key in a later one. No order within a bucket is required. -/
def OrderedBuckets (limit : ℕ) (bs : List Block) : Prop :=
  (∀ b ∈ bs, b.keys.length ≤ limit) ∧
    bs.Pairwise fun a b => ∀ x ∈ a.keys, ∀ y ∈ b.keys, x ≤ y

/-- Program points observed in the distribution sort. A sort has entry and return points;
a distribution branches into two subcalls or transfers one key, optionally finding a median. -/
inductive Mark where
  | enter | leave
  | fork | join
  | readKey | writeKey | median | done

/-- For a program `p`, a fixed partial labelling of its program counters, input words `xs` and
step count `steps`, record the labelled RAM states at times `0` through `steps - 1` in order,
none for zero steps. Word zero initially holds the input length. Using the completed trace
length gives pre-instruction states only. Beyond it the halted state is recorded at each
remaining time if its program counter is labelled. -/
def observations (p : List RAMInstr) (label : ℕ → Option Mark) (xs : List ℕ) (steps : ℕ) :
    List (Mark × RAMState) :=
  (List.range steps).filterMap fun i =>
    let s := ramExecN p i (ramInit (xs.length :: xs))
    (label s.pc).map fun m => (m, s)

/-- In program `p` the instruction at state `s` is an indirect load from `src` and the one at
`t` is an indirect store to `dst`. The accumulator at `t` equals the word at `src` in `s`.
Both states have the specified layout of live blocks, which excludes `dst`. This predicate
alone does not require that `s` and `t` occur in the same execution. -/
def Copies (p : List RAMInstr) (s t : RAMState) (live : List Block) (src dst : ℕ) : Prop :=
  Layout s live ∧ Layout t live ∧ dst ∉ live.flatMap Block.addresses ∧
    ∃ i j, p[s.pc]? = some (.load (.ind i)) ∧ s.regs i = src ∧
      p[t.pc]? = some (.store (.ind j)) ∧ t.regs j = dst ∧ t.acc = s.regs src

/-- After appending one key, a bucket within capacity stays intact with no median observation.
An overflow by one requires a median in the observed accumulator and two replacement blocks
partitioning the keys with multiplicity. The lower block takes the first half rounded down by
rank; the upper block contains the median and all its keys are at least the median. Ties can
straddle the split. Larger overflows are not allowed. -/
def AfterInsert (limit : ℕ) (b : Block) (events : List (Mark × RAMState))
    (replacement : List Block) : Prop :=
  if b.keys.length ≤ limit then events = [] ∧ replacement = [b]
  else b.keys.length = limit + 1 ∧ ∃ (s : RAMState) (lo hi : Block),
    events = [(.median, s)] ∧ replacement = [lo, hi] ∧
    (lo.keys ++ hi.keys).Perm b.keys ∧ lo.keys.length = b.keys.length / 2 ∧
    s.acc ∈ hi.keys ∧ (∀ x ∈ lo.keys, x ≤ s.acc) ∧ (∀ y ∈ hi.keys, s.acc ≤ y)

/-- Recursive distribution for program `p` and bucket capacity `limit`. The indices are the
initial runs and buckets, observed events, and remaining runs and resulting buckets. A branch
brackets two successive distributions with states storing the initial and final layouts,
passing all residual runs and buckets from the first call to the second. A leaf uses `Copies`
to transfer the front of a nonempty run to a free word at a bucket's end, advances that run
and applies `AfterInsert` to that bucket alone. At both the read and write the old layout must
be present. The final state stores all live blocks disjointly, with bounded, ordered buckets. -/
inductive Distribute (p : List RAMInstr) (limit : ℕ) :
    List Block → List Block → List (Mark × RAMState) → List Block → List Block → Prop where
  | transfer {rs rt bs bt : List Block} {src x : ℕ} {xs : List ℕ} {b : Block}
      {s t u : RAMState} {events : List (Mark × RAMState)} {new : List Block}
      (copy : Copies p s t (rs ++ ⟨src, x :: xs⟩ :: rt ++ bs ++ b :: bt)
        src (b.base + b.keys.length))
      (insert : AfterInsert limit ⟨b.base, b.keys ++ [x]⟩ events new)
      (stored : Layout u (rs ++ ⟨src + 1, xs⟩ :: rt ++ bs ++ new ++ bt))
      (order : OrderedBuckets limit (bs ++ new ++ bt)) :
      Distribute p limit (rs ++ ⟨src, x :: xs⟩ :: rt) (bs ++ b :: bt)
        ((.readKey, s) :: (.writeKey, t) :: events ++ [(.done, u)])
        (rs ++ ⟨src + 1, xs⟩ :: rt) (bs ++ new ++ bt)
  | branch {rs bs us cs vs ds : List Block} {left right : List (Mark × RAMState)}
      {s t : RAMState} (start : Layout s (rs ++ bs))
      (first : Distribute p limit rs bs left us cs)
      (second : Distribute p limit us cs right vs ds) (finish : Layout t (vs ++ ds)) :
      Distribute p limit rs bs ((.fork, s) :: left ++ right ++ [(.join, t)]) vs ds

/-- A sort call on a contiguous block, specified by a list of labelled states. At entry the
accumulator points to the block, whose words hold the input keys. At return the same range
holds their sorted permutation. Calls of size at most `cutoff` have no inner events. A larger
call recursively sorts the contiguous parts of a `SquarePartition`. Starting with one empty
bucket, `Distribute` uses program `p` for transfers and consumes all sorted runs, with bucket
capacity `⌊2√n⌋` for `n` keys. A second round of calls sorts the ordered buckets. Each round
has one child call per block in list order. Concatenating the buckets' sorted key lists must
give the sorted input list. This equality does not specify how the return layout is produced.
Matching the labelled states to an execution of `p` is a separate condition. -/
inductive SortCall (p : List RAMInstr) (cutoff : ℕ) : Block → List (Mark × RAMState) → Prop where
  | small {a : Block} {s t : RAMState} (size : a.keys.length ≤ cutoff)
      (base : s.acc = a.base) (input : Layout s [a]) (output : Layout t [a.sorted]) :
      SortCall p cutoff a [(.enter, s), (.leave, t)]
  | recursive {a : Block} {s t : RAMState} {parts rest buckets : List Block} {dest : ℕ}
      {first last : List (List (Mark × RAMState))} {middle : List (Mark × RAMState)}
      (size : cutoff < a.keys.length) (base : s.acc = a.base) (input : Layout s [a])
      (partition : SquarePartition a parts) (runs : List.Forall₂ (SortCall p cutoff) parts first)
      (dist : Distribute p (Nat.sqrt (4 * a.keys.length)) (parts.map Block.sorted) [⟨dest, []⟩]
        middle rest buckets)
      (empty : ∀ b ∈ rest, b.keys = [])
      (ordered : OrderedBuckets (Nat.sqrt (4 * a.keys.length)) buckets)
      (finish : List.Forall₂ (SortCall p cutoff) buckets last)
      (concat : buckets.flatMap (fun b => b.sorted.keys) = a.sorted.keys)
      (output : Layout t [a.sorted]) :
      SortCall p cutoff a ((.enter, s) :: first.flatten ++ middle ++ last.flatten ++ [(.leave, t)])

end Cslib.Algorithms.Lean.IdealCache.DistributionSort
