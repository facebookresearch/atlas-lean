/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.Lookup

@[expose] public section

example {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α} {b : β}
    (hl : (l.map Prod.fst).Nodup) (h : (a, b) ∈ l) : l.lookup a = some b :=
  List.lookup_eq_some_of_mem_of_nodup hl h

example : [(1, 10), (2, 20), (3, 30)].lookup 2 = some 20 :=
  List.lookup_eq_some_of_mem_of_nodup (by decide) (by decide)

-- With a repeated key the first entry wins, so distinct keys are needed.
example : ((1, 20) ∈ [(1, 10), (1, 20)]) ∧ [(1, 10), (1, 20)].lookup 1 = some 10 := by decide
