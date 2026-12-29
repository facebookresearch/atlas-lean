/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SatTranscript
meta import CSLibExt.Complexity.SatTranscript

/-! # Adaptive query histories, counterexamples to dishonest answers, and length caps -/

open Cslib.Complexity.SatTranscript
open Cslib.CookLevin (encodeCNF)
private abbrev H := List Bool × List (List Bool × Bool)
private def ask (p : H) : List Bool := match p.2 with
  | [] => encodeCNF [[(0,true)]]
  | [(_,true)] => encodeCNF [[]]
  | [(_,false)] => encodeCNF []
  | _ => [true,true,true,true,true,true,true]
private def accept (p : H) := p.2.length == 2
private def answers (i : Fin 4) := i == 0
private def allYes (_ : Fin 4) (_ : Fin 6) := true
private def allNo (_ : Fin 4) (_ : Fin 6) := false

-- The three queries have 6, 3 and 1 bits; the seven-bit query exceeds the cap.
#guard (encodeCNF [[(0,true)]]).length == 6 && (encodeCNF [[]]).length == 3
-- Four slots, but only two ordinary queries, then a cap stop, with no appended answer.
#guard replay 6 ask accept [] 4 [] answers allYes allNo == (true,12)
#guard !(replay 6 ask accept [] 4 [] answers allNo allNo).1
-- Lying about the first satisfiable query changes the second query. An appropriate universal
-- challenge catches the lie, even though a different challenge cannot refute it.
private def lie (i : Fin 4) := i == 1
#guard (replay 6 ask accept [] 4 [] lie allYes allNo).1
#guard !(replay 6 ask accept [] 4 [] lie allYes allYes).1

-- Fixing variable 0 to true satisfies the first clause and shortens the second to variable 0
-- (formerly variable 1).
#guard specialize 1 [[(0,true)],[(0,false),(1,true)]] (fun _ => true) == [[(0,true)]]
