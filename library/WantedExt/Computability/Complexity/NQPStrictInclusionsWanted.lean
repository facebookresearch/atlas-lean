/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.NQP
public import MathlibExt.Computability.Complexity

/-!
# NP ⊊ NQP ⊊ NEXP (wanted)

The target statement that nondeterministic quasi-polynomial time lies strictly between
nondeterministic polynomial time and nondeterministic exponential time.
-/

public section

namespace Cslib.Complexity.Classes.NQPStrictInclusionsWanted

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- **NP ⊊ NQP ⊊ NEXP.** The repository page of this statement states that nondeterministic
quasi-polynomial time lies strictly between nondeterministic polynomial time and
nondeterministic exponential time, $\mathrm{NP} \subsetneq \mathrm{NQP} \subsetneq
\mathrm{NEXP}$, and derives both separations from the nondeterministic time hierarchy theorem in
its general form for time-constructible bounds.

Source: for that theorem the page cites J. I. Seiferas, M. J. Fischer and A. R. Meyer,
*Separating nondeterministic time complexity classes*, Journal of the ACM 25 (1978), 146–167,
and S. Žák, *A Turing machine time hierarchy*, Theoretical Computer Science 26 (1983), 327–333
(not read; unverified). -/
public theorem_wanted NP_ssubset_NQP_and_NQP_ssubset_NEXP : NP ⊂ NQP ∧ NQP ⊂ NEXP

end Cslib.Complexity.Classes.NQPStrictInclusionsWanted
