/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.GeneralizedRegularExpression

/-!
# The generalized star-height problem

`generalizedStarHeightAtMostOne` states the open question of whether every regular language
over a finite alphabet has generalized star height at most one. It is a statement, not a
result: no regular language of generalized star height greater than one is known, and no
proof that there is none is known either.
-/

@[expose] public section

namespace Cslib.GeneralizedStarHeightWanted

open Cslib.Language

universe u

/-- **Generalized star height at most one.** Every language over a finite alphabet that is
accepted by a deterministic finite automaton (`Language.IsRegular`) is denoted, via
`GenRegExp.denote`, by a generalized regular expression over the same alphabet whose
generalized star height (`GenRegExp.starHeight`) is at most one. Complements are taken
relative to all words over the alphabet, and the alphabet may be empty.

Whether this holds is open: Pin, Straubing and Thérien note that no regular language of
generalized star height greater than one is known. OpenAI's unrefereed preprint
*Generalized Star Height at Most Three* claims the bound three in place of one.

Source: J.-É. Pin, H. Straubing and D. Thérien, Some results on the generalized star-height
problem, Information and Computation 101 (1992), 219–250, Introduction, p. 219, and
Section 1, pp. 221–222. -/
def generalizedStarHeightAtMostOne : Prop :=
  ∀ (α : Type u) [Finite α] (L : Language α), L.IsRegular → HasGenHeightLe L 1

end Cslib.GeneralizedStarHeightWanted
