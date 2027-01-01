/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Hardness
import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

/-- **MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete.** The decision problem MINIMUM DISJUNCTIVE
NORMAL FORM belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [LO9] MINIMUM DISJUNCTIVE NORMAL FORM; J. F.
Gimpel, "A method of producing a Boolean function having an arbitrarily prescribed prime implicant
table", IEEE Transactions on Electronic Computers EC-14 (1965), 485-488,
doi:10.1109/PGEC.1965.264175; E. Allender, L. Hellerstein, P. McCabe, T. Pitassi, and M. Saks,
"Minimizing disjunctive normal form formulas and AC⁰ circuits given a truth table", SIAM Journal on
Computing 38 (2008), 63-84, doi:10.1137/060664537. -/
public theorem minimumDisjunctiveNormalForm_npComplete :
    Cslib.Complexity.NPComplete minimumDisjunctiveNormalFormDec :=
  Cslib.Complexity.NPComplete.mk minimumDisjunctiveNormalForm_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumDisjunctiveNormalForm)

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
