/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryGrammarSubsequenceBasisDepth
public meta import CSLibExt.Computability.Languages.BinaryGrammarSubsequenceBasisDepth

open SubwordBasis
private def one (q a : Bool) := q=a
private def two (q l r : Bool) := q=true ∧ l=false ∧ r=false
example : Deriv one two true [false,false] (insert true ({false} ∪ {false})) 2 3 :=
  .branch ⟨rfl,rfl,rfl⟩ (.leaf rfl) (.leaf rfl)
