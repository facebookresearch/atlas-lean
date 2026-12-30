/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open SignedWordSystem

example : (Equation.boundedSolvable (k := 0) [] 0) = true := by decide

example : (Equation.boundedSolvable (k := 1) [(.inl 0,true)] 1) = false := by decide

example : (Equation.boundedSolvable (k := 1) [(.inr 0,false),(.inl 0,true)] 0) = false := by
  decide

example : (Equation.boundedSolvable (k := 1) [(.inr 0,false),(.inl 0,true)] 1) = true := by
  decide

example : Run.code [(0,false),(0,false),(1,true)] = [((0,2),false),((1,1),true)] := by
  decide

example : (PairCode.code (id : Fin 2 → Fin 2) (fun _ => true) [(0,true),(1,false)]).length =
    1 := by decide

example : (PairCode.code (id : Fin 2 → Fin 2) (fun _ => true) [(0,true),(1,true)]).length =
    2 := by decide
