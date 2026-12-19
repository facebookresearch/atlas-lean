/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.RelativizedPigeonhole
public import CSLibExt.Logics.Propositional.CNF.ResolutionSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Logic.LegacyPL.Pigeonhole

/-- The ordinary pigeonhole CNF for `n + 1` pigeons and `n` holes, with one positive
placement clause per pigeon and one negative exclusion clause per hole and distinct pair
of pigeons. Indices start at zero. -/
def formula (n : ℕ) : CNF :=
  RelativizedPigeonhole.placements (n + 1) n ++ RelativizedPigeonhole.separateP (n + 1) n

/-- Haken's exponential resolution lower bound: there is a real constant `c > 0` such that,
for every `n ≥ 1`, every resolution refutation of the ordinary pigeonhole formula for
`n + 1` pigeons and `n` holes has at least `2 ^ (c * n)` clauses. A refutation is an ordered
sequence ending with the empty clause; each line is an input clause or the resolvent of two
earlier lines. Its length counts all lines, including input clauses, and earlier lines may
be reused.

Source: J. Nordström, *Computability and Complexity 2022/23*, Lecture 20 scribe notes
(scribe S. F. de Rezende), definitions (2.1a)–(2.1b) and Theorem 2.1:
https://jakobnordstrom.se/teaching/CoCo23/lecturenotes/ScribeNotesLec20.pdf. -/
theorem_wanted exists_exponential_resolution_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (clauses : List CNFClause)
        (hderivation : CNF.DAGDerivation (formula n) clauses)
        (hlast : clauses.getLast? = some []),
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (clauses.length : ℝ)

end Cslib.Logic.LegacyPL.Pigeonhole
