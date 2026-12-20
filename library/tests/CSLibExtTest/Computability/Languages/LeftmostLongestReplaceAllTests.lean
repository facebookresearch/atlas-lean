/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Languages.LeftmostLongestReplaceAll
import Batteries.Tactic.Lint

/-! # Examples for leftmost-longest replaceAll -/

namespace Cslib.ReplaceAllWanted

open RegularExpression

-- The equality test chosen for the public interface agrees with any concrete one.
private theorem replaceAll_eq_scan {α : Type*} [Finite α] [d : DecidableEq α]
    (u : List α) (e : RegularExpression α) (v : List α) :
    replaceAll.val u e v = scan e v u := by
  change @scan α (Classical.decEq α) e v u = @scan α d e v u
  rw [Subsingleton.elim (Classical.decEq α) d]

private abbrev a : Fin 4 := 0
private abbrev b : Fin 4 := 1
private abbrev c : Fin 4 := 2
private abbrev d : Fin 4 := 3

-- Adjacent matches are both replaced.
example : replaceAll.val [a, b, a, b] (char a * char b) [d] = [d, d] := by
  rw [replaceAll_eq_scan]
  decide +kernel

-- Copy the unmatched prefix and suffix, and consume the entire longest run of a's.
example : replaceAll.val [b, a, a, c] (char a * (char a).star) [b] = [b, b, c] := by
  rw [replaceAll_eq_scan]
  decide +kernel

-- The empty word matches at both ends as well as between successive letters.
example : replaceAll.val [a, a, a, a] 1 [d] = [d, a, d, a, d, a, d, a, d] := by
  rw [replaceAll_eq_scan]
  decide +kernel

-- A nullable expression can also consume multiple letters before copying the next letter.
example : replaceAll.val [b, a, a, c] (char a).star [b] = [b, b, b, c, b] := by
  rw [replaceAll_eq_scan]
  decide +kernel

-- The match ab wins against the longer bcd because ab starts earlier.
example : replaceAll.val [a, b, c, d] (char a * char b + char b * char c * char d) [d] =
    [d, c, d] := by
  rw [replaceAll_eq_scan]
  decide +kernel

-- No match leaves the word alone; inserted text is not scanned again.
example : replaceAll.val [a, b, c] 0 [d] = [a, b, c] := by
  rw [replaceAll_eq_scan]
  decide +kernel

example : replaceAll.val [a] (char a) [a, a] = [a, a] := by
  rw [replaceAll_eq_scan]
  decide +kernel

end Cslib.ReplaceAllWanted

#print axioms Cslib.ReplaceAllWanted.replaceAll
#lint only unusedArguments in CSLibExt.Computability.Languages.LeftmostLongestReplaceAll
#lint only unusedArguments
