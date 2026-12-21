/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SYMMETRIC LATIN SQUARE COMPLETION is NP-complete

Source:
C. J. Colbourn, "Embedding partial Steiner triple systems is NP-complete", Journal of
Combinatorial Theory, Series A 35 (1983), 100-105, doi:10.1016/0097-3165(83)90031-6 (abstract:
"In so doing, it is proved that deciding whether a partial commutative quasigroup can be completed
to a commutative quasigroup is NP-complete"; the full text was not available to us).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

/-!
# Reduction from SAT to symmetric Latin square completion

INSTANCE: a symmetric partial Latin square of order `n`, i.e. a partial commutative quasigroup:
an `n × n` array, some cells filled with symbols from `{1, …, n}`, no symbol repeated in a row or
a column, and the filled cells symmetric (cell `(r, c)` is filled exactly when `(c, r)` is, with
the same symbol). QUESTION: can the empty cells be filled to give a symmetric Latin square, i.e.
the table of a commutative quasigroup on `n` elements?

The model is defined in `SymmetricLatinSquareCompletionDefs`. Membership in NP is proved
in `SymmetricLatinSquareCompletionMemNP`; the remaining target is the reduction from SAT.
-/

/-- **SAT reduces to SYMMETRIC LATIN SQUARE COMPLETION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Colbourn (1983). -/
public theorem_wanted satDec_polyManyOneRed_symmetricLatinSquareCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec symmetricLatinSquareCompletionDec

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
