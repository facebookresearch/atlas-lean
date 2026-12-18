/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Helpers for certificates that map variables

Internal helpers shared by membership proofs whose certificate holds one or more maps of variables,
each given as the list `T` of its pairs `(v, w)` of a variable and its image. There is one map in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and
`CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP`; in
`CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentMemNP` there is one map for each
query of the first union.

`tupleMapsTo` and `atomMapsTo` test that `T` sends a tuple to a tuple, position by position, and
an atom `(relation, argument tuple)` to an atom; `certificateOk` tests that `T` gives each variable
at most one image.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Internal.VariableMapCertificates

-- `T` maps the tuple `vs` onto the tuple `ws`: they have the same length, and `T` contains every
-- pair `(v, w)` of entries at the same position.
def tupleMapsTo (T : List (ℕ × ℕ)) (vs ws : List ℕ) : Bool :=
  decide (vs.length = ws.length) && (vs.zip ws).all fun p => T.contains p

-- `T` maps the atom `a` to the atom `b`: same relation name and mapped argument tuple.
def atomMapsTo (T : List (ℕ × ℕ)) (a b : ℕ × List ℕ) : Bool :=
  decide (a.1 = b.1) && tupleMapsTo T a.2 b.2

-- `T` gives each variable at most one image.
def certificateOk (T : List (ℕ × ℕ)) : Bool :=
  T.all fun p => T.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

end MetaMathlibExt.Complexity.NPComplete.Internal.VariableMapCertificates
