/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ETOL LANGUAGE MEMBERSHIP for a fixed grammar is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AL19] ETOL LANGUAGE MEMBERSHIP,
comment ("If `G` is fixed, the problem is in NP and there exist particular grammars for
which it is NP-complete, even if `G` is a "TOL grammar" (has no nonterminals) and is
`ε`-free");
J. van Leeuwen, "The membership question for ETOL-languages is polynomially complete",
Information Processing Letters 3 (1975), 138-143, doi:10.1016/0020-0190(75)90027-7
(Corollary 3.2).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
public import CSLibExt.Computability.CookLevin

/-!
# Hardness of membership for a fixed grammar

The reduction must supply one grammar for all inputs. For that grammar, `fixedGrammar_mem_NP`
provides the other half of NP-completeness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

/-- **SAT reduces to membership for some fixed well-formed, ε-free TOL grammar.** There is a
single grammar for all SAT inputs; the reduction is polynomial-time on encoded words.

For the underlying hardness result: Garey and Johnson (1979), [AL19], comment; van Leeuwen (1975),
Corollary 3.2. -/
public theorem_wanted exists_fixedGrammar_satReduction :
    ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
      Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (membershipDec G)

end MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
