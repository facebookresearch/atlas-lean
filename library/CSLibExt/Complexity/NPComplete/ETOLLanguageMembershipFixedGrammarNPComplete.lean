/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Membership is NP-complete for some fixed ε-free TOL grammar

This module proves `exists_tolGrammar_membership_npComplete`: some well-formed, `ε`-free TOL
grammar has an NP-complete membership problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

/-- **Membership is NP-complete for some fixed ε-free TOL grammar.** Some well-formed,
$\varepsilon$-free TOL grammar $G$ has a membership problem that belongs to NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/strings-and-puzzles/`
`grammars-and-regular-expressions/exists-tol-grammar-membership-np-complet.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness* (problem [AL19] ETOL LANGUAGE MEMBERSHIP,
comment)][garey1979computers] (not read; unverified) and [J. van Leeuwen, *The membership
question for ETOL-languages is polynomially complete* (Corollary 3.2)][vanLeeuwen1975etol]
(not read; unverified). -/
public theorem exists_tolGrammar_membership_npComplete :
    ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
      MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (membershipDec G) := by
  obtain ⟨G, hw, he, hr⟩ := exists_fixedGrammar_satReduction
  exact ⟨G, hw, he, ⟨fixedGrammar_mem_NP G hw he,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 hr⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
