/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
public import Mathlib.Data.Fintype.Basic
public meta import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
public meta import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex
public meta import Mathlib.Data.Fintype.Basic
public meta import Mathlib.Order.Fin.Basic
public meta import Mathlib.Order.WithBot

/-!
# Tests for the FM-index compressed de Bruijn construction model

These examples pin the bounded machine, execution-derived costs, source bit vectors and
rank-derived node identifiers.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstructionTest

open Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction.FMMachine
open Cslib.Bioinformatics.Indexing

example : spellLabels 1 [[0, 1], [1, 2], [2, 3]] = [0, 1, 2, 3] := rfl

example : nextVisits [0, 1, 0, 2] 0 = [1, 2] := rfl

example : recordAt [] 7 = emptyRecord := rfl

private def sampleRecord :
    Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex.NodeRecord where
  len := 5
  lb := 7
  size := 3
  suffixLb := 11

example : recordsMemory [sampleRecord] 0 = 1 := rfl
example : recordsMemory [sampleRecord] 1 = 5 := rfl
example : recordsMemory [sampleRecord] 2 = 7 := rfl
example : recordsMemory [sampleRecord] 3 = 3 := rfl
example : recordsMemory [sampleRecord] 4 = 11 := rfl
example : rightBitsBase [sampleRecord] = 5 := rfl
example : bitRanks [true, false, true] = [1, 1, 2] := rfl
example : bitVectorMemory [true, false, true] [1, 1, 2] 5 5 = 3 := rfl
example : bitVectorMemory [true, false, true] [1, 1, 2] 5 6 = 1 := rfl
example : bitVectorMemory [true, false, true] [1, 1, 2] 5 7 = 1 := rfl
example : bitVectorMemory [true, false, true] [1, 1, 2] 5 9 = 1 := rfl
example : leftBitsBase [sampleRecord] [true, false, true] = 12 := rfl
example : indexMemory [sampleRecord] [true, false, true] [1, 1, 2]
    [false, true] [0, 1] 12 = 2 := rfl
example : indexMemory [sampleRecord] [true, false, true] [1, 1, 2]
    [false, true] [0, 1] 15 = 1 := rfl
example : patternBase [sampleRecord] [true, false, true] [false, true] = 17 := rfl

/-! The paper's Fig. 1 single-sequence example pins both bit vectors and rank-derived ids. -/
private abbrev figText : List (Fin 4) :=
  [0, 1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
private abbrev figString : List (WithBot (Fin 4)) := BWT.withSentinel figText
private def figLabel (xs : List (Fin 4)) : List (WithBot (Fin 4)) := xs.map (↑)
private def figTacg := figLabel [3, 0, 1, 2]
private def figActa := figLabel [0, 1, 3, 0]
private def figCgta := figLabel [1, 2, 3, 0]
private def figStop := figLabel [1, 2] ++ [⊥]
private def figRecords :=
  [figTacg, figActa, figCgta, figStop].map (nodeRecord 3 figString)

#guard rightMaxBits 3 figString =
  [false, true, false, true, false, false, false, false, false, false, false,
   false, false, false, false]
#guard leftMaxBits 3 figString =
  [false, false, false, false, false, false, false, false, true, false, false,
   true, false, false, false]
#guard figRecords =
  [⟨4, 12, 3, 1⟩, ⟨4, 4, 1, 8⟩, ⟨4, 6, 2, 10⟩, ⟨3, 5, 1, 5⟩]
#guard figRecords.map (sourceRecordId 3 figString) = [0, 1, 2, 3]
#guard searchExtension 3 figString figRecords (figLabel [3, 0, 1, 2]) = 0
#guard searchExtension 3 figString figRecords (figLabel [0, 1, 3]) = 1
#guard searchExtension 3 figString figRecords (figLabel [2, 2, 2]) = 0

/-! Boundary orders: the sentinel row is never in `B_l`, and the whole string has id zero. -/
private abbrev sentinelOnly : List (WithBot (Fin 4)) := BWT.withSentinel []
private def sentinelRecord := nodeRecord 1 sentinelOnly sentinelOnly
private def wholeFigRecord := nodeRecord figString.length figString figString

#guard leftMaxBits 1 sentinelOnly = [false]
#guard sourceRecordId 1 sentinelOnly sentinelRecord = 0
#guard leftMaxBits figString.length figString = List.replicate figString.length false
#guard sourceRecordId figString.length figString wholeFigRecord = 0

/-! Stop-node search: Algorithm 4 may use `2(ℓ + k - 1)` Ψ steps before the sentinel row. -/
private abbrev stopText : List (Fin 4) := [0, 1, 2, 3, 3]
private abbrev stopString : List (WithBot (Fin 4)) := BWT.withSentinel stopText
private def stopRecord : NodeRecord := ⟨6, 1, 1, 4⟩
private def stopPattern := figLabel [1, 2]

#guard recordString stopString stopRecord = stopString
#guard recordEndsInSentinel stopString stopRecord
#guard sourceRecordId 2 stopString stopRecord = 0
#guard searchExtension 2 stopString [stopRecord] stopPattern = 3
#guard searchPsiBound 2 (searchExtension 2 stopString [stopRecord] stopPattern) = 8

private def sampleGraph : ExplicitGraph where
  nodes :=
    [{ len := 2, positions := [0], successors := [1, 2] },
     { len := 2, positions := [1], successors := [2] },
     { len := 2, positions := [2], successors := [] }]
  walk := [0, 1, 2]

example : explicitEdgeCount sampleGraph = 3 := rfl

example : replayExplicitGraph
    [.node 2, .position 0 0, .successor 0 1, .visit 0, .node 2] =
    { nodes :=
        [{ len := 2, positions := [0], successors := [1] },
         { len := 2, positions := [], successors := [] }],
      walk := [0] } := rfl

example : explicitNodeLabel [0, 1, 2, 3] { len := 2, positions := [1], successors := [] } =
    [1, 2] := rfl

example : alphabetLog (Fin 4) = 2 := rfl

private def smallL : List (WithBot (Fin 4)) := [⊥, (0 : Fin 4)]

private def readFirst : FMProgram :=
  [.indexSymbol 0 1 1, .halt]

example : (run readFirst smallL 1 (initialState 16 [0])).registers 1 = 0 := rfl

example : runCost readFirst smallL 1 (initialState 16 [0]) = 2 := rfl

example : generatedIntervals readFirst smallL 1 (initialState 16 [0]) = 0 := rfl

private def arithmetic : FMProgram :=
  [.set 0 6 1, .set 1 7 2, .mul 2 0 1 3, .halt]

example : (run arithmetic smallL 3 (initialState 16 [])).registers 2 = 42 := rfl

/-- Even pure word-RAM arithmetic is charged one transition per instruction. -/
example : runCost arithmetic smallL 3 (initialState 16 []) = 3 := rfl

private def oversizedSet : FMProgram :=
  [.set 0 999 1, .halt]

/-- Mutable values are logarithmic-width words, not unbounded natural-number oracles. -/
example : wordModulus (α := Fin 4) oversizedSet (initialState 1 []) = 90 := rfl
example : (run oversizedSet smallL 1 (initialState 1 [])).registers 0 = 9 := rfl

private def twoPsi : FMProgram :=
  [.psi 0 1 1, .psi 1 2 2, .halt]

example : psiSteps twoPsi smallL 2 (initialState 16 [0]) = 2 := rfl
example : runCost twoPsi smallL 2 (initialState 16 [0]) = 4 := rfl

private def oneBackward : FMProgram :=
  [.backwardExtend 0 1 2 3 4 1, .halt]

example : backwardSteps oneBackward smallL 1 (initialState 16 [0, 0, 2]) = 1 := rfl
example : runCost oneBackward smallL 1 (initialState 16 [0, 0, 2]) = 2 := rfl

private def oneLf : FMProgram :=
  [.lf 0 1 1, .halt]

example : lfSteps oneLf smallL 1 (initialState 16 [0]) = 1 := rfl

private def getIntervals : FMProgram :=
  [.intervalSymbols 0 1 2 1, .halt]

private def intervalInitial : FMMachineState :=
  initialState 16 [0, 2, 10]

/-! An empty interval is charged like one wavelet-tree query, here two steps, and `halt` nothing. -/
#guard runCost getIntervals smallL 1 (initialState 16 [0, 0, 10]) = 2
#guard stepCost [.halt] smallL (initialState 16 []) = 0

/-! On an actual BWT `psiRow` inverts `LF`. With a repeated sentinel `LF` is the identity, so the
value at row `1` is `1`; a row without preimage gives `0`. -/
#guard (List.range figString.length).all fun r =>
  psiRow (BWT.bwt figText) (BWT.lf (BWT.bwt figText) r) == r
#guard psiRow ([⊥, ⊥] : List (WithBot (Fin 4))) 1 = 1
#guard psiRow ([⊥, ⊥] : List (WithBot (Fin 4))) 2 = 0

#guard generatedIntervals getIntervals smallL 1 intervalInitial = 2
#guard runCost getIntervals smallL 1 intervalInitial = 4
#guard (run getIntervals smallL 1 intervalInitial).memory 10 = 2
#guard (run getIntervals smallL 1 intervalInitial).memory 11 = 0
#guard (run getIntervals smallL 1 intervalInitial).memory 12 = 1

private def emitOneRecord : FMProgram :=
  [.emitRecord 0 1 2 3 1, .halt]

example : (run emitOneRecord smallL 1 (initialState 16 [5, 7, 3, 11])).records =
    [sampleRecord] := rfl

example : runCost emitOneRecord smallL 1 (initialState 16 [5, 7, 3, 11]) = 1 := rfl

private def emitBitIndex : FMProgram :=
  [.set 0 1 1, .emitRightMaxBit 0 2, .emitRightMaxRank 0 3, .set 0 0 4,
   .emitLeftMaxBit 0 5, .emitLeftMaxRank 0 6, .halt]

#guard (run emitBitIndex smallL 6 (initialState 16 [])).rightMaxBits = [true]
#guard (run emitBitIndex smallL 6 (initialState 16 [])).rightMaxRanks = [1]
#guard (run emitBitIndex smallL 6 (initialState 16 [])).leftMaxBits = [false]
#guard (run emitBitIndex smallL 6 (initialState 16 [])).leftMaxRanks = [0]
example : runCost emitBitIndex smallL 6 (initialState 16 []) = 6 := rfl

/-- Entering the source start `k`-mer is never a source merge step. -/
example {α : Type*} [DecidableEq α] (k : ℕ) (S u : List α) :
    ¬SourceMerges k S u (S.take k) := by
  simp [SourceMerges]

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstructionTest
