/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.StringConstraints.RecompressionSoundness

open Cslib.AutomatedReasoning.StringConstraints

private abbrev V := Fin 2

private def wrappingExample : WordEq Bool V :=
  ⟨[.inr 0, .inr 1], [.inl true, .inl true, .inl false, .inr 1]⟩

private def smallSolution : V → List Bool := fun i ↦ if i = 0 then [true] else [false, true]

example : (wrappingExample.wrapVariable 0 [true] [false]).lhs =
    [.inl true, .inr 0, .inl false, .inr 1] := by decide +kernel

example : (wrappingExample.replaceVariable 0 []).lhs = [.inr 1] := by decide +kernel

example : (wrappingExample.wrapVariable 0 [true] [false]).Satisfies smallSolution := rfl

example : wrappingExample.Satisfies
    (Function.update smallSolution 0 [true, true, false]) := by
  exact WordEq.satisfies_of_replaceVariable 0 [.inl true, .inr 0, .inl false] (by rfl)

example : (Function.update smallSolution 0 [true, true, false]) 1 = [false, true] := by
  decide +kernel

private def explicitWord : List (Bool ⊕ V) :=
  [.inl true, .inl false, .inr 0, .inl true, .inl false, .inl true]

-- Both disjoint occurrences compress; the intervening variable is not inspected.
example : compressPatternAux (wordPrefixCompression (V := V) [true, false])
    explicitWord.length explicitWord =
    [.inl (.inr ()), .inr 0, .inl (.inr ()), .inl (.inl true)] := by decide +kernel

-- For overlapping occurrences the scan selects the leftmost disjoint one.
example : compressPatternAux (wordPrefixCompression (V := V) [true, true]) 3
    [.inl true, .inl true, .inl true] =
    [.inl (.inr ()), .inl (.inl true)] := by decide +kernel

example : compressPatternAux (wordPrefixCompression (V := V) []) 2
    [.inl true, .inr 0] = [.inl (.inl true), .inr 0] := by decide +kernel

example : compressPatternAux (blockPrefixCompression (V := V) true) 7
    [.inl true, .inl true, .inr 0, .inl true, .inl false, .inl true, .inl true] =
    [.inl (.inr 2), .inr 0, .inl (.inr 1), .inl (.inl false), .inl (.inr 2)] := by
  decide +kernel

private def blockEquation : WordEq Bool V := ⟨[.inr 0], [.inl true, .inl true]⟩

example : blockEquation.Satisfies (fun _ ↦ [true, true]) := rfl

example : (blockEquation.compressWith (blockPrefixCompression true)).Satisfies
    (fun _ ↦ [Sum.inr 2]) := rfl

example : WordEq.SoundReduction blockEquation
    (blockEquation.compressWith (blockPrefixCompression true)) :=
  blockEquation.compressBlocks_sound _

-- A result with a fresh letter has to decode to old letters even inside a variable image.
example : evalWord (fun _ : V ↦ [true, true, true, true, true])
    (expandPattern (fun n : Nat ↦ List.replicate n true) [.inr 0, .inl (.inr 2)]) =
    [true, true, true, true, true, true, true] := rfl

example : ∃ σ : V → List Bool, blockEquation.Satisfies σ :=
  blockEquation.compressBlocks_sound true ⟨fun _ ↦ [Sum.inr 2], rfl⟩

-- A wrong decoder cannot account for a removed constant: the expansion really checks it.
example : expandPattern (fun _ : Unit ↦ [false]) ([.inl (.inr ())] : List ((Bool ⊕ Unit) ⊕ V)) ≠
    [.inl true] := by decide +kernel

-- The public `compressWith` scans each whole side (input-length fuel).
private def blockSides : WordEq Bool V :=
  ⟨[.inr 0], [.inl true, .inl false, .inl true, .inl true, .inl false]⟩

example : (blockSides.compressWith (blockPrefixCompression true)).rhs =
    [.inl (.inr 1), .inl (.inl false), .inl (.inr 2), .inl (.inl false)] := by decide +kernel

private def pairSides : WordEq Bool V :=
  ⟨[.inl true, .inl false, .inr 1, .inl true, .inl false], [.inr 0]⟩

example : (pairSides.compressWith (wordPrefixCompression [true, false])).lhs =
    [.inl (.inr ()), .inr 1, .inl (.inr ())] := by decide +kernel
