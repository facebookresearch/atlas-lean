/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.BuildLists

/-!
# Reading literals and retaining their labels

Use a default value outside the list, test all entries, compare labels, and
keep the order of the first occurrences.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun p : List (ℕ × Bool) × ℕ => p.1.getD p.2 (0, false)) :=
  MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories.rawGetD _

example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun l : List Bool => l.all fun b => b) :=
  MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories.rawAll
    (p := fun t : List Bool × Bool => t.2) .id .snd

example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun p : ℕ × ℕ => p.1 == p.2) :=
  MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories.rawEq .fst .snd

example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun l : List ℕ => l.eraseDups) := RawLists.unique

example : ([3, 2, 1, 3, 2] : List ℕ).eraseDups = [3, 2, 1] := by decide
