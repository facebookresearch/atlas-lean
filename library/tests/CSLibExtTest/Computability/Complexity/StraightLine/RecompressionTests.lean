/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.StraightLine.Recompression.Decide
meta import CSLibExt.Computability.Complexity.StraightLine.Recompression.Decide

/-!
# Equality of grammar-compressed strings by recompression

Equal strings built by different rules, strings differing in one place, empty strings, and
nonterminals that name no earlier rule.
-/

open Cslib.Complexity.StraightLine Cslib.Complexity.StraightLine.Recompression

-- Rules 0 and 1 are the letters `7` and `9`; rules 2 to 4 are one, two and four copies of `79`;
-- rule 5 describes the string of rule 4 in another way, and rule 6 swaps its last two letters;
-- rules 7 and 8 are `7 ^ 12` built in two ways; rule 9 is empty; rule 10 names a later rule and
-- itself.
private meta def g : Grammar :=
  [[(7, 1)], [(9, 1)], [(0, 0), (1, 0)], [(2, 0), (2, 0)], [(3, 0), (3, 0)],
    [(3, 0), (2, 0), (7, 1), (9, 1)], [(3, 0), (2, 0), (9, 1), (7, 1)],
    [(7, 12)], [(7, 5), (0, 0), (0, 0), (7, 5)], [], [(11, 0), (10, 0)]]

#guard eval g 4 == [7, 9, 7, 9, 7, 9, 7, 9]
#guard eval g 5 == eval g 4
#guard eval g 6 == [7, 9, 7, 9, 7, 9, 9, 7]
#guard eval g 10 == []
#guard eval g 20 == []
#guard lens g == [1, 1, 2, 4, 8, 8, 8, 12, 12, 0, 0]

-- Equal strings.
#guard recompEq 12 g 4 5
#guard recompEq 12 g 7 8
#guard recompEq 12 g 9 10
#guard recompEq 12 g 9 20
-- Different strings, of equal and of different lengths.
#guard !recompEq 12 g 4 6
#guard !recompEq 12 g 3 4
#guard !recompEq 12 g 0 1
#guard !recompEq 12 g 4 9

-- Twenty doublings of `79` followed by `7`, and `7` followed by twenty doublings of `97`, are the same
-- string of `2 ^ 21 + 1` letters.
private meta def doublings (a b : ℕ) : Grammar :=
  [[(a, 1), (b, 1)]] ++ (List.range 20).map fun i => [(i, 0), (i, 0)]

private meta def shifted : Grammar :=
  doublings 7 9 ++ (doublings 9 7).map (·.map fun s => if s.2 = 0 then (s.1 + 21, 0) else s) ++
    [[(20, 0), (7, 1)], [(7, 1), (41, 0)], [(41, 0), (7, 1)]]

#guard (lens shifted).getD 42 0 == 2 * 2 ^ 20 + 1
#guard recompEq 200 shifted 42 43
#guard !recompEq 200 shifted 42 44
#guard !recompEq 200 shifted 20 41
