/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.OracleThreeSATDefs

/-!
# Oracle 3-SAT is NEXP-complete

`MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete.oracle_three_sat_nexp_complete`
states that Oracle 3-SAT (`oracleThreeSatDec`, defined in
`CSLibExt.Complexity.KeyTheorems.OracleThreeSATDefs`) lies in `NEXP` and that every decision
problem in `NEXP` has a polynomial-time many-one reduction to it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete

open Cslib.Complexity.Classes

/-- **Oracle 3-SAT is NEXP-complete.** Deciding whether a Boolean formula
$\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ on $r + 3m + 3$ variables, given explicitly together with
$r$ and $m$, admits a Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ with
$\psi(z, i_1, i_2, i_3, A(i_1), A(i_2), A(i_3)) = 1$ for all $z \in \{0,1\}^r$ and
$i_1, i_2, i_3 \in \{0,1\}^m$ (`oracleThreeSatDec`) is a problem in $\mathrm{NEXP}$, and every
decision problem in $\mathrm{NEXP}$ has a polynomial-time many-one reduction to it.

Source: L. Babai, L. Fortnow and C. Lund, "Non-deterministic exponential time has two-prover
interactive protocols", Computational Complexity 1(1) (1991), 3–40, Section 4.2, Definition 4.1
and Proposition 4.2 (not read; unverified). -/
public theorem_wanted oracle_three_sat_nexp_complete :
    oracleThreeSatDec ∈ NEXP ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ NEXP → Cslib.CookLevin.PolyManyOneRed L oracleThreeSatDec

end MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete
