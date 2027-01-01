/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijn
public import CSLibExt.Bioinformatics.Indexing.BWT
public import Mathlib.Data.Nat.Log

/-!
# FM-index construction interface for compressed de Bruijn graphs

This module gives a precise interface for the construction and query theorem of Beller and
Ohlebusch (2016). It reuses the compressed de Bruijn nodes and adjacency relation from
`CompressedDeBruijn` and the suffix-array records and bit-vector index from
`CompressedDeBruijnIndex`.

An implicit graph is exactly one canonically ordered `NodeRecord` for every source compressed node.
The source's first `k`-mer is an explicit start boundary: compaction never merges into it. An
explicit graph stores each node's label length, increasing occurrence list and occurrence-ordered
successor list; labels are recovered from the indexed string and positions rather than copied into
the output. Pattern search returns a path of implicit node identifiers exactly when the pattern
occurs, and predecessor queries expose the backward traversal supported by the FM-index.

`FMInstruction` is a first-order word-RAM instruction set with FM-index primitives. Five finite
programs are fixed before the alphabet, text, pattern or node identifier. Arithmetic, memory,
branches and each output write cost one transition; FM-index instructions carry their wavelet-tree
cost. The evaluator derives outputs, Algorithm 2's generated-interval count, executed Ψ counts and
total cost from concrete runs. There is no arbitrary Lean-function, oracle-transition,
self-reported count or free pure-computation constructor. The theorem in
`WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexConstructionWanted` asks for one
uniform program tuple and constant satisfying the source's construction and query bounds. The run
predicates ask a program for the outputs of the source's algorithms and for upper bounds on its
counts and its cost, not for the source's own sequence of steps.

This module models the single-sequence case `S = t$` (`d = 1`). Distinct separator occurrences and
multiple explicit walks from the full pan-genome presentation are not represented.

## Reference

* T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome
  analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 20, Lemmas 1--4 and
  Algorithms 1--4, <https://doi.org/10.1186/s13015-016-0083-7>.
* T. Beller and E. Ohlebusch, *Erratum to: A representation of a compressed de Bruijn graph for
  pan-genome analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 28,
  correction to Algorithm 2, <https://doi.org/10.1186/s13015-016-0090-8>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Bioinformatics.Assembly.CompressedDeBruijn
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Indexing.SuffixArraySearch
open Cslib.Bioinformatics.Indexing

/-- Events emitted by Algorithm 3. Replaying them gives the explicit graph; each node, position,
successor and walk visit therefore comes from an executed machine instruction. -/
inductive ExplicitGraphEvent where
  /-- Append a node with this label length and empty position/successor lists. -/
  | node (len : ℕ)
  /-- Append one occurrence position to a node. -/
  | position (node position : ℕ)
  /-- Append one occurrence-ordered successor to a node. -/
  | successor (node successor : ℕ)
  /-- Append one node identifier to the spelling walk. -/
  | visit (node : ℕ)

/-- Instructions of a uniform word-RAM with FM-index primitives. Arithmetic, branches, memory
accesses and individual output writes cost one step. FM-index instructions have the wavelet-tree
cost assigned by `FMMachine.stepCost`. There is no instruction containing an arbitrary Lean
function, output value, transition relation or cost annotation. -/
inductive FMInstruction where
  | halt
  | set (dst value next : ℕ)
  | copy (dst src next : ℕ)
  | add (dst left right next : ℕ)
  | sub (dst left right next : ℕ)
  | mul (dst left right next : ℕ)
  | div (dst left right next : ℕ)
  | mod (dst left right next : ℕ)
  | load (dst address next : ℕ)
  | store (address src next : ℕ)
  | branchZero (test zeroNext nonzeroNext : ℕ)
  | jump (next : ℕ)
  | indexLength (dst next : ℕ)
  | indexSymbol (row dst next : ℕ)
  | indexRank (symbol row dst next : ℕ)
  | indexCountLess (symbol dst next : ℕ)
  | backwardExtend (symbol lo hi outLo outHi next : ℕ)
  | lf (row dst next : ℕ)
  | psi (row dst next : ℕ)
  | intervalSymbols (lo hi base next : ℕ)
  | emitRecord (len lb size suffixLb next : ℕ)
  | emitRightMaxBit (src next : ℕ)
  | emitRightMaxRank (src next : ℕ)
  | emitLeftMaxBit (src next : ℕ)
  | emitLeftMaxRank (src next : ℕ)
  | emitGraphNode (len next : ℕ)
  | emitGraphPosition (node position next : ℕ)
  | emitGraphSuccessor (node successor next : ℕ)
  | emitGraphVisit (node next : ℕ)
  | searchNone (next : ℕ)
  | searchStart (next : ℕ)
  | searchPrepend (node next : ℕ)
  | predecessorClear (next : ℕ)
  | predecessorAppend (node next : ℕ)
deriving DecidableEq, Repr

/-- A word-RAM/FM-index program. Addresses outside the list execute `halt`. -/
abbrev FMProgram := List FMInstruction

/-- Complete state of the machine. The input BWT is intentionally absent: only the FM-index
instructions in `FMInstruction` can inspect the index supplied to `FMMachine.step`. -/
structure FMMachineState where
  /-- Largest input-size parameter for this run. Mutable words are reduced modulo a linear
  function of this bound, the alphabet size and the finite program size. -/
  wordBound : ℕ
  /-- Current finite-program address. -/
  pc : ℕ
  /-- Random-access word registers. -/
  registers : ℕ → ℕ
  /-- Random-access word memory. -/
  memory : ℕ → ℕ
  /-- Write-only stream of implicit node records. -/
  records : List NodeRecord
  /-- Write-only Algorithm 1 stream for `B_r`. -/
  rightMaxBits : List Bool
  /-- Write-only Algorithm 1 inclusive-rank stream for `B_r`. -/
  rightMaxRanks : List ℕ
  /-- Write-only Algorithm 1 stream for `B_l`. -/
  leftMaxBits : List Bool
  /-- Write-only Algorithm 1 inclusive-rank stream for `B_l`. -/
  leftMaxRanks : List ℕ
  /-- Write-only Algorithm 3 graph events. -/
  graphEvents : List ExplicitGraphEvent
  /-- Algorithm 4 path result. -/
  searchResult : Option (List ℕ)
  /-- Write-only predecessor-result stream. -/
  predecessors : List ℕ

/-- The five uniform programs requested by the theorem. Their finite instruction lists are fixed
before the alphabet, text, order, pattern or node identifier is supplied. -/
structure FMCompressedDeBruijnPrograms where
  /-- Algorithm 1: construct `B_r` and `B_l`. -/
  constructBitVectors : FMProgram
  /-- Algorithm 2: construct the implicit node records. -/
  constructImplicit : FMProgram
  /-- Algorithm 3: emit the explicit graph. -/
  constructExplicit : FMProgram
  /-- Algorithm 4: search for a pattern. -/
  search : FMProgram
  /-- Traverse one implicit edge backwards. -/
  predecessors : FMProgram

/-- The logarithmic wavelet-tree factor for an alphabet plus the unique sentinel. -/
def alphabetLog (α : Type*) [Fintype α] : ℕ :=
  Nat.log2 (max 2 (Fintype.card α + 1))

namespace FMMachine

/-- Modulus for mutable machine words. It is linear in the run's input bound, alphabet size
and finite program size, so each word has logarithmic width. -/
def wordModulus {α : Type*} [Fintype α]
    (program : FMProgram) (s : FMMachineState) : ℕ :=
  max 2 ((program.length + 16) * (max s.wordBound (Fintype.card α) + 1))

/-- Normalize a natural into one machine word. -/
def toWord {α : Type*} [Fintype α]
    (program : FMProgram) (s : FMMachineState) (value : ℕ) : ℕ :=
  value % wordModulus (α := α) program s

/-- Update one register with a bounded word and jump. -/
def setRegister {α : Type*} [Fintype α] (program : FMProgram)
    (s : FMMachineState) (r value next : ℕ) : FMMachineState :=
  { s with
    pc := next
    registers := Function.update s.registers r (toWord (α := α) program s value) }

/-- Store one bounded word and jump. -/
def writeMemory {α : Type*} [Fintype α] (program : FMProgram)
    (s : FMMachineState) (address value next : ℕ) : FMMachineState :=
  { s with
    pc := next
    memory := Function.update s.memory address (toWord (α := α) program s value) }

/-- Write a length-prefixed list of bounded words into memory. -/
def writeList {α : Type*} [Fintype α] (program : FMProgram) (s : FMMachineState)
    (memory : ℕ → ℕ) (base : ℕ) (values : List ℕ) : ℕ → ℕ :=
  fun address =>
    if address = base then toWord (α := α) program s values.length
    else if base < address ∧ address ≤ base + values.length then
      toWord (α := α) program s (values.getD (address - base - 1) 0)
    else memory address

/-- Order rank of a letter, with zero reserved for the sentinel. -/
def symbolCode {α : Type*} [Fintype α] [LinearOrder α] : WithBot α → ℕ
  | ⊥ => 0
  | (a : α) => 1 + (Finset.univ.filter fun b => b < a).card

/-- Rank by an order code, without choosing an inverse enumeration of the alphabet. -/
def rankCode {α : Type*} [Fintype α] [LinearOrder α]
    (L : List (WithBot α)) (code row : ℕ) : ℕ :=
  (L.take row).countP fun c => symbolCode c = code

/-- The C-array entry of an order code. -/
def countLessCode {α : Type*} [Fintype α] [LinearOrder α]
    (L : List (WithBot α)) (code : ℕ) : ℕ :=
  L.countP fun c => symbolCode c < code

/-- Canonically ordered distinct symbols in a half-open BWT interval. -/
def symbolsInInterval {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (lo hi : ℕ) : List (WithBot α) :=
  (((L.drop lo).take (hi - lo)).eraseDups).mergeSort fun a b => decide (a ≤ b)

/-- The first row `r < |L|` with `LF(r) = row`, and `0` if there is none. On an actual BWT the map
`LF` permutes the rows, and for `row < |L|` this is the inverse LF row Ψ. On other lists it is only
this search: for `L = [⊥, ⊥]`, where the sentinel repeats, `LF` is the identity and the value at row
`1` is `1`. -/
def psiRow {α : Type*} [LinearOrder α] (L : List (WithBot α)) (row : ℕ) : ℕ :=
  ((List.range L.length).filter fun r => decide (BWT.lf L r = row)).headD 0

/-- The current instruction, with an address past the program interpreted as halt. -/
def current (program : FMProgram) (s : FMMachineState) : FMInstruction :=
  program.getD s.pc .halt

/-- One deterministic word-RAM/FM-index transition. Every state change below is fixed by the
instruction, current state and indexed last column. -/
def step {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) (s : FMMachineState) : FMMachineState :=
  match current program s with
  | .halt => s
  | .set dst value next => setRegister (α := α) program s dst value next
  | .copy dst src next => setRegister (α := α) program s dst (s.registers src) next
  | .add dst left right next =>
      setRegister (α := α) program s dst (s.registers left + s.registers right) next
  | .sub dst left right next =>
      setRegister (α := α) program s dst (s.registers left - s.registers right) next
  | .mul dst left right next =>
      setRegister (α := α) program s dst (s.registers left * s.registers right) next
  | .div dst left right next =>
      setRegister (α := α) program s dst (s.registers left / s.registers right) next
  | .mod dst left right next =>
      setRegister (α := α) program s dst (s.registers left % s.registers right) next
  | .load dst address next =>
      setRegister (α := α) program s dst (s.memory (s.registers address)) next
  | .store address src next =>
      writeMemory (α := α) program s (s.registers address) (s.registers src) next
  | .branchZero test zeroNext nonzeroNext =>
      { s with pc := if s.registers test = 0 then zeroNext else nonzeroNext }
  | .jump next => { s with pc := next }
  | .indexLength dst next => setRegister (α := α) program s dst L.length next
  | .indexSymbol row dst next =>
      setRegister (α := α) program s dst (symbolCode (L.getD (s.registers row) ⊥)) next
  | .indexRank symbol row dst next =>
      setRegister (α := α) program s dst (rankCode L (s.registers symbol) (s.registers row)) next
  | .indexCountLess symbol dst next =>
      setRegister (α := α) program s dst (countLessCode L (s.registers symbol)) next
  | .backwardExtend symbol lo hi outLo outHi next =>
      let code := s.registers symbol
      let base := countLessCode L code
      { s with
        pc := next
        registers := Function.update
          (Function.update s.registers outLo
            (toWord (α := α) program s (base + rankCode L code (s.registers lo))))
          outHi (toWord (α := α) program s (base + rankCode L code (s.registers hi))) }
  | .lf row dst next => setRegister (α := α) program s dst (BWT.lf L (s.registers row)) next
  | .psi row dst next => setRegister (α := α) program s dst (psiRow L (s.registers row)) next
  | .intervalSymbols lo hi base next =>
      let values := (symbolsInInterval L (s.registers lo) (s.registers hi)).map symbolCode
      { s with
        pc := next
        memory := writeList (α := α) program s s.memory (s.registers base) values }
  | .emitRecord len lb size suffixLb next =>
      { s with pc := next, records := s.records ++
          [{ len := s.registers len, lb := s.registers lb, size := s.registers size,
             suffixLb := s.registers suffixLb }] }
  | .emitRightMaxBit src next =>
      { s with
        pc := next
        rightMaxBits := s.rightMaxBits ++ [decide (s.registers src ≠ 0)] }
  | .emitRightMaxRank src next =>
      { s with pc := next, rightMaxRanks := s.rightMaxRanks ++ [s.registers src] }
  | .emitLeftMaxBit src next =>
      { s with
        pc := next
        leftMaxBits := s.leftMaxBits ++ [decide (s.registers src ≠ 0)] }
  | .emitLeftMaxRank src next =>
      { s with pc := next, leftMaxRanks := s.leftMaxRanks ++ [s.registers src] }
  | .emitGraphNode len next =>
      { s with pc := next, graphEvents := s.graphEvents ++ [.node (s.registers len)] }
  | .emitGraphPosition node position next =>
      { s with
        pc := next
        graphEvents := s.graphEvents ++ [.position (s.registers node) (s.registers position)] }
  | .emitGraphSuccessor node successor next =>
      { s with
        pc := next
        graphEvents := s.graphEvents ++ [.successor (s.registers node) (s.registers successor)] }
  | .emitGraphVisit node next =>
      { s with pc := next, graphEvents := s.graphEvents ++ [.visit (s.registers node)] }
  | .searchNone next => { s with pc := next, searchResult := none }
  | .searchStart next => { s with pc := next, searchResult := some [] }
  | .searchPrepend node next =>
      { s with
        pc := next
        searchResult := some (s.registers node :: s.searchResult.getD []) }
  | .predecessorClear next => { s with pc := next, predecessors := [] }
  | .predecessorAppend node next =>
      { s with pc := next, predecessors := s.predecessors ++ [s.registers node] }

/-- Cost of the current actual transition. Word-RAM instructions and `indexLength` cost one, and
`halt` costs nothing. A wavelet-tree query costs `alphabetLog α`; `getIntervals` costs that much per
generated interval, with one wavelet-query charge for an empty result. -/
def stepCost {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) (s : FMMachineState) : ℕ :=
  match current program s with
  | .halt => 0
  | .indexLength _ _ => 1
  | .indexSymbol _ _ _ | .indexRank _ _ _ _ | .indexCountLess _ _ _ |
      .backwardExtend _ _ _ _ _ _ | .lf _ _ _ | .psi _ _ _ => alphabetLog α
  | .intervalSymbols lo hi _ _ =>
      max 1 (symbolsInInterval L (s.registers lo) (s.registers hi)).length * alphabetLog α
  | _ => 1

/-- State after exactly `steps` transitions. -/
def run {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → FMMachineState
  | 0, s => s
  | steps + 1, s => run program L steps (step program L s)

/-- Cost accumulated by exactly `steps` transitions. It is derived from the actual run and cannot
be supplied by a program or output. -/
def runCost {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → ℕ
  | 0, _ => 0
  | steps + 1, s => stepCost program L s + runCost program L steps (step program L s)

/-- A run stops at its first halt after exactly `steps` transitions. -/
def HaltsIn {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) (initial : FMMachineState)
    (steps : ℕ) (final : FMMachineState) : Prop :=
  run program L steps initial = final ∧ current program final = .halt ∧
    ∀ i, i < steps → current program (run program L i initial) ≠ .halt

/-- Intervals generated by all executed `getIntervals` instructions. -/
def generatedIntervals {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → ℕ
  | 0, _ => 0
  | steps + 1, s =>
      (match current program s with
       | .intervalSymbols lo hi _ _ =>
           (symbolsInInterval L (s.registers lo) (s.registers hi)).length
       | _ => 0) + generatedIntervals program L steps (step program L s)

/-- Number of executed Ψ instructions. -/
def psiSteps {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → ℕ
  | 0, _ => 0
  | steps + 1, s =>
      (match current program s with | .psi _ _ _ => 1 | _ => 0) +
        psiSteps program L steps (step program L s)

/-- Number of executed backward-extension instructions. -/
def backwardSteps {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → ℕ
  | 0, _ => 0
  | steps + 1, s =>
      (match current program s with | .backwardExtend _ _ _ _ _ _ => 1 | _ => 0) +
        backwardSteps program L steps (step program L s)

/-- Number of executed LF instructions. -/
def lfSteps {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (L : List (WithBot α)) : ℕ → FMMachineState → ℕ
  | 0, _ => 0
  | steps + 1, s =>
      (match current program s with | .lf _ _ _ => 1 | _ => 0) +
        lfSteps program L steps (step program L s)

/-- Initialize a bounded-word run with finite input registers, an input memory image and empty
output streams. -/
def initialState (wordBound : ℕ) (inputs : List ℕ)
    (memory : ℕ → ℕ := fun _ => 0) : FMMachineState where
  wordBound := wordBound
  pc := 0
  registers := fun r => inputs.getD r 0
  memory := memory
  records := []
  rightMaxBits := []
  rightMaxRanks := []
  leftMaxBits := []
  leftMaxRanks := []
  graphEvents := []
  searchResult := none
  predecessors := []

end FMMachine

/-- The node string represented by `(len, lb, size, suffixLb)`. -/
def recordString {α : Type*} [LinearOrder α] (S : List α) (r : NodeRecord) : List α :=
  (rowSuffix S r.lb).take r.len

/-- The `k`-mer beginning one position after suffix-array row `r`. -/
def shiftedRowKmer {α : Type*} [LinearOrder α] (k : ℕ) (S : List α) (r : ℕ) : List α :=
  (S.drop ((suffixArray S).getD r S.length + 1)).take k

/-- Bit `B_l[r]` from Algorithm 1: row `r` is the right boundary of a non-right-maximal
`k`-mer whose one-position shift is left-maximal. -/
def leftMaxBit {α : Type*} [LinearOrder α] (k : ℕ) (S : List α) (r : ℕ) : Bool :=
  let u := rowKmer k S r
  decide (k < (rowSuffix S r).length ∧ ¬IsRightMaximal S u ∧
    r + 1 = (saSearch S u).2 ∧ IsLeftMaximal S (shiftedRowKmer k S r))

/-- Bit vector `B_l` used with `B_r` to assign the paper's constant-time node identifiers. -/
def leftMaxBits {α : Type*} [LinearOrder α] (k : ℕ) (S : List α) : List Bool :=
  (List.range S.length).map (leftMaxBit k S)

/-- Empty record used only by total out-of-range lookups. -/
def emptyRecord : NodeRecord where
  len := 0
  lb := 0
  size := 0
  suffixLb := 0

/-- Total lookup of an implicit node identifier. -/
def recordAt (records : List NodeRecord) (id : ℕ) : NodeRecord :=
  records.getD id emptyRecord

/-- Whether `id` names an implicit node record. -/
def ValidRecordId (records : List NodeRecord) (id : ℕ) : Prop :=
  id < records.length

/-- The source-aware merge step. Algorithm 2 treats the virtual character before `S[0]` as
`$`, and Lemma 1 exempts a start node from the ordinary left-maximal boundary rule. Consequently the
first `k`-mer always starts a node even when degree-based compaction would merge into its label. -/
def SourceMerges {α : Type*} [DecidableEq α] (k : ℕ) (S u v : List α) : Prop :=
  Merges k S u v ∧ v ≠ S.take k

/-- A compressed node under the source's start-node convention: a maximal nonempty chain of source
merge steps, all of whose entries are `k`-mers of `S`. -/
def IsSourceCompressedNode {α : Type*} [DecidableEq α]
    (k : ℕ) (S : List α) (P : List (List α)) : Prop :=
  P ≠ [] ∧ (∀ x ∈ P, x ∈ nodes k S) ∧ P.IsChain (SourceMerges k S) ∧
    (∀ x ∈ P.head?, ∀ u, ¬SourceMerges k S u x) ∧
      ∀ x ∈ P.getLast?, ∀ w, ¬SourceMerges k S x w

/-- Whether a record's recovered label is the unique stop node of the single-sequence model. -/
def recordEndsInSentinel {α : Type*} [LinearOrder α]
    (S : List (WithBot α)) (r : NodeRecord) : Bool :=
  decide ((recordString S r).getLast? = some ⊥)

/-- Zero-based identifier assigned by Algorithms 1--2. Right-maximal suffixes use rank on `B_r`,
non-right-maximal nodes use rank on `B_l`, and the unique stop node follows both groups. -/
def sourceRecordId {α : Type*} [LinearOrder α]
    (k : ℕ) (S : List (WithBot α)) (r : NodeRecord) : ℕ :=
  let Br := rightMaxBits k S
  let Bl := leftMaxBits k S
  let rightMax := Br.count true / 2
  if rightMaxBit k S r.suffixLb then
    (rank1 Br r.suffixLb + 1) / 2 - 1
  else if recordEndsInSentinel S r then
    rightMax + Bl.count true
  else
    rightMax + rank1 Bl (r.suffixLb - 1)

/-- Exact implicit representation in the paper's identifier order: each in-range list index equals
the identifier computed by rank on `B_r` or `B_l`, and the list contains precisely one record for
each source compressed node. The record fields inherit `nodeRecord`'s documented formal convention:
for the stop node, `suffixLb` is the final `k`-mer interval rather than the paper's sentinel row. -/
def IsImplicitRepresentation {α : Type*} [LinearOrder α] (k : ℕ)
    (S : List (WithBot α)) (records : List NodeRecord) : Prop :=
  records.Nodup ∧
    (∀ id, id < records.length → sourceRecordId k S (recordAt records id) = id) ∧
    ∀ r, r ∈ records ↔
      ∃ P : List (List (WithBot α)), IsSourceCompressedNode k S P ∧
        r = nodeRecord k S (DeBruijn.spell P)

/-- Two labels are adjacent exactly when they label adjacent source compressed nodes. -/
def LabelsAdjacent {α : Type*} [DecidableEq α] (k : ℕ) (S u v : List α) : Prop :=
  ∃ P Q : List (List α), IsSourceCompressedNode k S P ∧ IsSourceCompressedNode k S Q ∧
    DeBruijn.spell P = u ∧ DeBruijn.spell Q = v ∧ CompressedAdj k S P Q

/-- Two implicit records are adjacent when their represented strings label adjacent nodes. -/
def RecordsAdjacent {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (a b : NodeRecord) : Prop :=
  LabelsAdjacent k S (recordString S a) (recordString S b)

/-- Spell overlapping labels: retain the first and drop `overlap` letters from each successor. -/
def spellLabels {α : Type*} (overlap : ℕ) : List (List α) → List α
  | [] => []
  | w :: ws => w ++ ws.flatMap fun v => v.drop overlap

/-- Represented labels of a path of implicit node identifiers. -/
def recordPathLabels {α : Type*} [LinearOrder α] (S : List α) (records : List NodeRecord)
    (ids : List ℕ) : List (List α) :=
  ids.map fun id => recordString S (recordAt records id)

/-- String spelled by an implicit path. -/
def spellRecordPath {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (ids : List ℕ) : List α :=
  spellLabels (k - 1) (recordPathLabels S records ids)

/-- A nonempty in-range path through the implicit graph. -/
def IsRecordPath {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (ids : List ℕ) : Prop :=
  ids ≠ [] ∧ (∀ id ∈ ids, ValidRecordId records id) ∧
    ids.IsChain fun i j => RecordsAdjacent k S (recordAt records i) (recordAt records j)

/-- Correct output of Algorithm 4. A successful result is endpoint-minimal: deleting either
endpoint node would no longer spell a string containing the pattern, so the path has no padding. -/
def IsPatternSearchResult {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (pattern : List α) (result : Option (List ℕ)) : Prop :=
  (result.isSome ↔ pattern <:+: S) ∧
    ∀ ids, result = some ids → IsRecordPath k S records ids ∧
      pattern <:+: spellRecordPath k S records ids ∧
      (ids.length = 1 ∨ ¬ pattern <:+: spellRecordPath k S records ids.tail) ∧
      (ids.length = 1 ∨ ¬ pattern <:+: spellRecordPath k S records ids.dropLast)

/-- Correct duplicate-free backward traversal from an implicit node. -/
def IsPredecessorResult {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (id : ℕ) (result : List ℕ) : Prop :=
  ValidRecordId records id ∧ result.Nodup ∧ ∀ j, j ∈ result ↔
    ValidRecordId records j ∧
      RecordsAdjacent k S (recordAt records j) (recordAt records id)

/-- One node of the source's explicit representation. The source stores the label length, not the
label itself, together with its occurrence and occurrence-ordered successor lists. -/
structure ExplicitNode where
  /-- Recovered node-label length. -/
  len : ℕ
  /-- Increasing occurrence positions. -/
  positions : List ℕ
  /-- Occurrence-ordered successor identifiers. -/
  successors : List ℕ
deriving DecidableEq, Repr

/-- Explicit compressed graph and the node-occurrence walk spelling the indexed string. -/
structure ExplicitGraph where
  /-- Nodes indexed by their source identifiers. -/
  nodes : List ExplicitNode
  /-- Single-sequence occurrence walk. -/
  walk : List ℕ
deriving DecidableEq, Repr

/-- Empty explicit node used by total lookup. -/
def emptyExplicitNode : ExplicitNode where
  len := 0
  positions := []
  successors := []

/-- Total lookup of an explicit node identifier. -/
def explicitNodeAt (G : ExplicitGraph) (id : ℕ) : ExplicitNode :=
  G.nodes.getD id emptyExplicitNode

/-- The node label recovered from its first occurrence and stored length. -/
def explicitNodeLabel {α : Type*} (S : List α) (node : ExplicitNode) : List α :=
  (S.drop (node.positions.headD 0)).take node.len

/-- Apply one actually emitted Algorithm 3 event. -/
def applyExplicitGraphEvent (G : ExplicitGraph) : ExplicitGraphEvent → ExplicitGraph
  | .node len =>
      { G with
        nodes := G.nodes ++ [{ len := len, positions := [], successors := [] }] }
  | .position id position =>
      { G with
        nodes := G.nodes.modify id fun v =>
          { v with positions := v.positions ++ [position] } }
  | .successor id successor =>
      { G with
        nodes := G.nodes.modify id fun v =>
          { v with successors := v.successors ++ [successor] } }
  | .visit id => { G with walk := G.walk ++ [id] }

/-- Replay the explicit graph from the machine's output events. -/
def replayExplicitGraph (events : List ExplicitGraphEvent) : ExplicitGraph :=
  events.foldl applyExplicitGraphEvent { nodes := [], walk := [] }

/-- Successors encountered after visits to `id`, in visit order. -/
def nextVisits (walk : List ℕ) (id : ℕ) : List ℕ :=
  ((walk.zip walk.tail).filter fun e => decide (e.1 = id)).map Prod.snd

/-- String spelled by the explicit graph's occurrence walk. -/
def spellExplicitWalk {α : Type*} (k : ℕ) (S : List α) (G : ExplicitGraph) : List α :=
  spellLabels (k - 1) (G.walk.map fun id => explicitNodeLabel S (explicitNodeAt G id))

/-- Number `N` of occurrence-ordered explicit adjacency-list entries. -/
def explicitEdgeCount (G : ExplicitGraph) : ℕ :=
  (G.nodes.map fun v => v.successors.length).sum

/-- Exact explicit representation. Labels are recovered from `(len, posList)` as in the source;
there is no unbudgeted stored copy of each label. -/
def IsExplicitRepresentation {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (G : ExplicitGraph) : Prop :=
  G.nodes.length = records.length ∧
    (∀ id, id < G.nodes.length →
      explicitNodeLabel S (explicitNodeAt G id) = recordString S (recordAt records id)) ∧
    (G.nodes.map (explicitNodeLabel S)).Nodup ∧
    (∀ id ∈ G.walk, id < G.nodes.length) ∧
    G.walk.IsChain (fun i j => LabelsAdjacent k S
      (explicitNodeLabel S (explicitNodeAt G i))
      (explicitNodeLabel S (explicitNodeAt G j))) ∧
    spellExplicitWalk k S G = S ∧
    (∀ id, id < G.nodes.length →
      ∃ P : List (List α), IsSourceCompressedNode k S P ∧
        let label := DeBruijn.spell P
        (explicitNodeAt G id).len = label.length ∧
        (explicitNodeAt G id).positions = occurrences label S ∧
        explicitNodeLabel S (explicitNodeAt G id) = label ∧
        (explicitNodeAt G id).successors = nextVisits G.walk id ∧
        ∀ j, j ∈ (explicitNodeAt G id).successors ↔
          j < G.nodes.length ∧ LabelsAdjacent k S label
            (explicitNodeLabel S (explicitNodeAt G j))) ∧
    ∀ P : List (List α), IsSourceCompressedNode k S P →
      ∃ id, id < G.nodes.length ∧
        explicitNodeLabel S (explicitNodeAt G id) = DeBruijn.spell P

/-- One field of a record in the canonical input-memory layout. -/
def recordField (r : NodeRecord) : ℕ → ℕ
  | 0 => r.len
  | 1 => r.lb
  | 2 => r.size
  | _ => r.suffixLb

/-- Input-memory layout for a record list: its length, then four cells per record. -/
def recordsMemory (records : List NodeRecord) (address : ℕ) : ℕ :=
  if address = 0 then records.length
  else
    let offset := address - 1
    recordField (recordAt records (offset / 4)) (offset % 4)

/-- First cell after the canonical record-list layout. -/
def rightBitsBase (records : List NodeRecord) : ℕ :=
  1 + 4 * records.length

/-- Inclusive rank table for a bit vector. -/
def bitRanks (bits : List Bool) : List ℕ :=
  (List.range bits.length).map (rank1 bits)

/-- Cells used by a length-prefixed, interleaved bit/rank representation. -/
def bitVectorCells (bits : List Bool) : ℕ :=
  1 + 2 * bits.length

/-- Length-prefixed, interleaved bit/rank memory for constant-time `rank₁`. -/
def bitVectorMemory (bits : List Bool) (ranks : List ℕ) (base address : ℕ) : ℕ :=
  if address = base then bits.length
  else if base < address then
    let offset := address - base - 1
    let row := offset / 2
    if offset % 2 = 0 then if bits.getD row false then 1 else 0
    else ranks.getD row 0
  else 0

/-- First cell of the `B_l` representation. -/
def leftBitsBase (records : List NodeRecord) (rightBits : List Bool) : ℕ :=
  rightBitsBase records + bitVectorCells rightBits

/-- Input-memory layout for records and both bit vectors with inclusive rank support. -/
def indexMemory (records : List NodeRecord)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (address : ℕ) : ℕ :=
  let rightBase := rightBitsBase records
  let leftBase := leftBitsBase records rightBits
  if address < rightBase then recordsMemory records address
  else if address < leftBase then bitVectorMemory rightBits rightRanks rightBase address
  else bitVectorMemory leftBits leftRanks leftBase address

/-- First cell after the complete implicit-index layout. -/
def patternBase (records : List NodeRecord) (rightBits leftBits : List Bool) : ℕ :=
  leftBitsBase records rightBits + bitVectorCells leftBits

/-- Input-memory layout for the implicit index followed by a length-prefixed, order-coded
pattern. -/
def indexAndPatternMemory {α : Type*} [Fintype α] [LinearOrder α]
    (records : List NodeRecord)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (pattern : List α)
    (address : ℕ) : ℕ :=
  let base := patternBase records rightBits leftBits
  if address < base then
    indexMemory records rightBits rightRanks leftBits leftRanks address
  else if address = base then pattern.length
  else match pattern[address - base - 1]? with
    | none => 0
    | some a => FMMachine.symbolCode (a : WithBot α)

/-- Initial state for Algorithm 1. Register 0 contains `k`; `n` bounds text-sized words. -/
def bitVectorInitialState (n k : ℕ) : FMMachineState :=
  FMMachine.initialState n [k]

/-- Initial state for Algorithm 2. Registers 0--2 contain `k` and the bases of `B_r` and `B_l`. -/
def implicitInitialState (n k : ℕ)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) : FMMachineState :=
  FMMachine.initialState n
    [k, rightBitsBase [], leftBitsBase [] rightBits]
    (indexMemory [] rightBits rightRanks leftBits leftRanks)

/-- Initial state for Algorithm 3. Registers 0--3 contain `k`, record count and the bases of `B_r`
and `B_l`. -/
def explicitInitialState (n k : ℕ) (records : List NodeRecord)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) : FMMachineState :=
  FMMachine.initialState n
    [k, records.length, rightBitsBase records, leftBitsBase records rightBits]
    (indexMemory records rightBits rightRanks leftBits leftRanks)

/-- Initial state for Algorithm 4. Registers 0--5 contain `k`, record count, both bit-vector bases,
pattern base and pattern length. The word bound includes text and pattern lengths. -/
def searchInitialState {α : Type*} [Fintype α] [LinearOrder α]
    (n k : ℕ) (records : List NodeRecord)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (pattern : List α) : FMMachineState :=
  FMMachine.initialState (n + pattern.length)
    [k, records.length, rightBitsBase records, leftBitsBase records rightBits,
      patternBase records rightBits leftBits, pattern.length]
    (indexAndPatternMemory records rightBits rightRanks leftBits leftRanks pattern)

/-- Initial state for predecessor traversal. Registers 0--4 contain `k`, record count, both
bit-vector bases and the node id. -/
def predecessorInitialState (n k : ℕ) (records : List NodeRecord)
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (id : ℕ) : FMMachineState :=
  FMMachine.initialState n
    [k, records.length, rightBitsBase records, leftBitsBase records rightBits, id]
    (indexMemory records rightBits rightRanks leftBits leftRanks)

/-- Largest stored node-label length, derived from the records rather than a search result. -/
def maxNodeLength (records : List NodeRecord) : ℕ :=
  (records.map NodeRecord.len).foldl max 0

/-- Number `ℓ` from Algorithm 4 for a pattern's `k`-suffix. For every represented node containing
that suffix, a candidate counts the letters from the occurrence's end to the node's end. The source
identifier construction makes the containing node unique; taking the minimum also makes this
semantic quantity total for malformed inputs. An absent suffix has extension zero. -/
def searchExtension {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (pattern : List α) : ℕ :=
  let suffix := pattern.drop (pattern.length - k)
  let candidates := (List.range records.length).flatMap fun id =>
    let label := recordString S (recordAt records id)
    (occurrences suffix label).map fun position => label.length - (position + k)
  match candidates with
  | [] => 0
  | candidate :: rest => rest.foldl min candidate

/-- The upper bound on the Ψ steps of a search in `IsPatternSearchRun`. The source's Algorithm 4
uses exactly `2ℓ` steps at a non-stop node and can use `2(ℓ + k - 1)` at a stop node, because it
continues to the sentinel row before correcting `ℓ`; for `k ≥ 1` the bound covers both cases. A
program that satisfies the predicate need not use as many steps as Algorithm 4. -/
def searchPsiBound (k extension : ℕ) : ℕ :=
  2 * (extension + k - 1)

/-- A terminating Algorithm 1 execution producing exactly the two source bit vectors. -/
def IsBitVectorConstructionRun {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (k : ℕ) (S L : List (WithBot α))
    (steps : ℕ) (final : FMMachineState) : Prop :=
  FMMachine.HaltsIn program L (bitVectorInitialState S.length k) steps final ∧
    final.rightMaxBits = rightMaxBits k S ∧
    final.rightMaxRanks = bitRanks (rightMaxBits k S) ∧
    final.leftMaxBits = leftMaxBits k S ∧
    final.leftMaxRanks = bitRanks (leftMaxBits k S)

/-- A terminating Algorithm 2 execution with exact records. Its at-most-`2n` interval count is
restricted to this run, exactly as in the source's amortized analysis. -/
def IsImplicitConstructionRun {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (k : ℕ) (S L : List (WithBot α))
    (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ)
    (steps : ℕ) (final : FMMachineState) : Prop :=
  FMMachine.HaltsIn program L
      (implicitInitialState S.length k rightBits rightRanks leftBits leftRanks) steps final ∧
    IsImplicitRepresentation k S final.records ∧
    final.records.length ≤ S.length ∧
    FMMachine.generatedIntervals program L steps
        (implicitInitialState S.length k rightBits rightRanks leftBits leftRanks) ≤ 2 * S.length

/-- A terminating Algorithm 3 execution. Its graph is replayed from individual output events and
its total cost is derived from the execution. -/
def IsExplicitConstructionRun {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (C k : ℕ) (S L : List (WithBot α))
    (records : List NodeRecord) (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) : Prop :=
  ∃ steps final,
    FMMachine.HaltsIn program L
        (explicitInitialState S.length k records rightBits rightRanks leftBits leftRanks)
        steps final ∧
      let G := replayExplicitGraph final.graphEvents
      IsExplicitRepresentation k S records G ∧
        explicitEdgeCount G ≤ S.length ∧
        FMMachine.runCost program L steps
            (explicitInitialState S.length k records rightBits rightRanks leftBits leftRanks) ≤
          C * max 1 (explicitEdgeCount G) * alphabetLog α

/-- A terminating execution with the result of Algorithm 4. Its Ψ count is at most `searchPsiBound`,
twice the sum of the semantic extension `ℓ` of the pattern's `k`-suffix inside its source node and
the source's stop-node correction `k - 1`; the exact counts of Algorithm 4 are not asked for. The
cost budget depends only on semantic input/output quantities, so padding the run cannot buy extra
time. -/
def IsPatternSearchRun {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (C k : ℕ) (S L : List (WithBot α))
    (records : List NodeRecord) (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (pattern : List α) : Prop :=
  ∃ steps final,
    FMMachine.HaltsIn program L
        (searchInitialState S.length k records rightBits rightRanks leftBits leftRanks pattern)
        steps final ∧
      IsPatternSearchResult k S records (pattern.map (↑)) final.searchResult ∧
      let extension := searchExtension k S records (pattern.map (↑))
      FMMachine.psiSteps program L steps
          (searchInitialState S.length k records rightBits rightRanks leftBits leftRanks pattern) ≤
        searchPsiBound k extension ∧
      extension ≤ maxNodeLength records ∧
      FMMachine.runCost program L steps
          (searchInitialState S.length k records rightBits rightRanks leftBits leftRanks pattern) ≤
        C * (pattern.length + extension) * alphabetLog α

/-- A terminating backward traversal with output-sensitive total time. The paper states that the
implicit representation supports efficient backward traversal but does not isolate this bound; the
clause records the cost induced by its rank identifiers and interval-listing primitives. -/
def IsPredecessorRun {α : Type*} [Fintype α] [LinearOrder α]
    (program : FMProgram) (C k : ℕ) (S L : List (WithBot α))
    (records : List NodeRecord) (rightBits : List Bool) (rightRanks : List ℕ)
    (leftBits : List Bool) (leftRanks : List ℕ) (id : ℕ) : Prop :=
  ∃ steps final,
    FMMachine.HaltsIn program L
        (predecessorInitialState S.length k records rightBits rightRanks leftBits leftRanks id)
        steps final ∧
      IsPredecessorResult k S records id final.predecessors ∧
      FMMachine.runCost program L steps
          (predecessorInitialState S.length k records rightBits rightRanks leftBits leftRanks id) ≤
        C * (1 + final.predecessors.length) * alphabetLog α

/-- The uniform programs implement the single-sequence (`d = 1`) specialization of Algorithms
1--4. The bound `1 ≤ k ≤ |S|` is the necessary valid-order precondition for these definitions. -/
def ImplementsFMCompressedDeBruijn (A : FMCompressedDeBruijnPrograms) (C : ℕ)
    (α : Type*) [Fintype α] [LinearOrder α] : Prop :=
  ∀ (t : List α) (k : ℕ), 1 ≤ k → k ≤ (BWT.withSentinel t).length →
    let S := BWT.withSentinel t
    let L := BWT.bwt t
    ∃ bitSteps bitFinal graphSteps graphFinal,
      IsBitVectorConstructionRun A.constructBitVectors k S L bitSteps bitFinal ∧
        IsImplicitConstructionRun A.constructImplicit k S L
          bitFinal.rightMaxBits bitFinal.rightMaxRanks
          bitFinal.leftMaxBits bitFinal.leftMaxRanks graphSteps graphFinal ∧
        FMMachine.runCost A.constructBitVectors L bitSteps
            (bitVectorInitialState S.length k) +
          FMMachine.runCost A.constructImplicit L graphSteps
            (implicitInitialState S.length k
              bitFinal.rightMaxBits bitFinal.rightMaxRanks
              bitFinal.leftMaxBits bitFinal.leftMaxRanks) ≤
              C * S.length * alphabetLog α ∧
        IsExplicitConstructionRun A.constructExplicit C k S L graphFinal.records
          bitFinal.rightMaxBits bitFinal.rightMaxRanks
          bitFinal.leftMaxBits bitFinal.leftMaxRanks ∧
        (∀ pattern : List α, k ≤ pattern.length →
          IsPatternSearchRun A.search C k S L graphFinal.records
            bitFinal.rightMaxBits bitFinal.rightMaxRanks
            bitFinal.leftMaxBits bitFinal.leftMaxRanks pattern) ∧
        ∀ id, ValidRecordId graphFinal.records id →
          IsPredecessorRun A.predecessors C k S L graphFinal.records
            bitFinal.rightMaxBits bitFinal.rightMaxRanks
            bitFinal.leftMaxBits bitFinal.leftMaxRanks id

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
