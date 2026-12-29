/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseScan

open Cslib.Bioinformatics.Indexing.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse.Sym

-- Order the symbols over a two-letter alphabet as `# < ⊣ < 0 < 1`; the identification below holds
-- for any linear order.
local instance : LinearOrder (Sym (Fin 2)) := by
  let code : Sym (Fin 2) → ℕ
    | start => 0
    | stop => 1
    | letter a => a.val + 2
  refine LinearOrder.lift' code ?_
  intro x y h
  cases x <;> cases y <;> simp_all [code, Fin.val_inj]

-- For `w = 1` and the trigger `0`, the scan of `T = 101` emits the phrases `#10` and `01⊣` of
-- `#101⊣`, in text order.
example : scanOccurrences 1 {m : List (Fin 2) | m = [0]} [1, 0, 1] =
    [[start, letter 1, letter 0], [letter 0, letter 1, stop]] := by
  decide

-- The set of phrases.
example : (scanDictionaryAndParse 1 {m : List (Fin 2) | m = [0]} [1, 0, 1]).1 =
    {[start, letter 1, letter 0], [letter 0, letter 1, stop]} := by
  decide

-- The trigger `0` occurs twice in `T = 00`: the phrases are `#0`, `00` and `0⊣`.
example : scanOccurrences 1 {m : List (Fin 2) | m = [0]} [0, 0] =
    [[start, letter 0], [letter 0, letter 0], [letter 0, stop]] := by
  decide

-- The theorem identifies the scanned output with the dictionary and the parse.
example : (dictionary 1 {m : List (Fin 2) | m = [0]} [1, 0, 1],
      parse 1 {m : List (Fin 2) | m = [0]} [1, 0, 1]) =
    scanDictionaryAndParse 1 {m : List (Fin 2) | m = [0]} [1, 0, 1] :=
  (scanDictionaryAndParse_eq (by decide) (by simp)).symm
