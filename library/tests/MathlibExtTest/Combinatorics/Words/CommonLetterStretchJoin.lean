/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.CommonLetterStretchJoin
public meta import MathlibExt.Combinatorics.Words.CommonLetterStretchJoin

open StretchJoin
#guard (merge (runs [1,1,2]) (runs [1,2,2])).map spell == some [1,1,2,2]
#guard merge (runs [1,2,1]) (runs [1,2]) == none
#guard merge (runs ([] : List Nat)) (runs []) == some []
example : Grows [1,1,2] [1,1,2,2] ∧ Grows [1,2,2] [1,1,2,2] :=
  (joinLaw [1,1,2] [1,2,2]).2.2 [(1,1),(2,1)] (by decide)
