/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.SquareGapBlocks
public meta import CSLibExt.Computability.Languages.SquareGapBlocks

open SquareGap
local notation "squareGap" => Cslib.Language.blockExcess (Set.range fun k : ℕ => k * k)
example : [false,true,true] ∈ squareGap := ⟨1,1,⟨1,rfl⟩,rfl⟩
example : [] ∈ squareGap := ⟨0,0,⟨0,rfl⟩,rfl⟩
example : List.replicate 2 false ++ List.replicate 6 true ∈ squareGap :=
  (distinguish (i:=0) (j:=2) (by decide)).1
example : List.replicate 6 true ∉ squareGap := (distinguish (i:=0) (j:=2) (by decide)).2
