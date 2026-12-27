/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

/-!
# LAMBEK CALCULUS DERIVABILITY is NP-complete

INSTANCE: a sequent `Γ → A` of the Lambek calculus `L`, where `Γ` is a finite sequence of types
and `A` is a type, types being built from primitive types `p₀, p₁, …` with the binary
connectives `·` (product), `/` and `\`. QUESTION: is `Γ → A` derivable in `L`?

`CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs` provides the types, sequent
calculus ([M. Pentus, *Lambek calculus is NP-complete* (Section 1)][pentus2006lambek]
(not read; unverified)), postfix parser, and decision problem `lambekCalculusDerivabilityDec`, and
`CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityMemNP` proves membership in
`Cslib.Complexity.NP`. This module states the remaining polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`).

## References

- [M. Pentus, *Lambek calculus is NP-complete*][pentus2006lambek] (not read; unverified).
-/

/-- **SAT reduces to LAMBEK CALCULUS DERIVABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Pentus (2006). -/
public theorem_wanted satDec_polyManyOneRed_lambekCalculusDerivability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lambekCalculusDerivabilityDec

end MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability
