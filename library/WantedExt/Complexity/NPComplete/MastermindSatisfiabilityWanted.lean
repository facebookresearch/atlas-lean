/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MASTERMIND SATISFIABILITY is NP-complete

Source:
J. Stuckman and G.-Q. Zhang, "Mastermind is NP-complete", INFOCOMP Journal of Computer
Science 5(2) (2006), 25-28, arXiv:cs/0512049 (Definition 2.1, Section 2.1, Theorem 2.1).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

/-!
# MASTERMIND SATISFIABILITY is NP-complete

Stuckman and Zhang's Mastermind Satisfiability Problem (MSP). Codes are tuples of length `ℓ`
over `κ` colors. The Mastermind score of a guess `x` against a code `y` is the pair
`ρ(x, y) = (b, w - b)`, where `b = #{i | xᵢ = yᵢ}` counts the black pegs (right color in the
right position) and `w = ∑ⱼ min(#{i | xᵢ = j}, #{i | yᵢ = j})` counts the color matches
irrespective of position, so `w - b` counts the white pegs.

INSTANCE: a set `G` of guesses in `[κ]^ℓ`, with a Mastermind score `(b_g, w_g)` for each
`g ∈ G`. QUESTION: is there a code `s ∈ [κ]^ℓ` with `ρ(g, s) = (b_g, w_g)` for every `g ∈ G`?
The source states the problem "for `κ > 1`".

Colors are `0, …, κ - 1` instead of the source's `1, …, κ`. A guess is a list of `ℓ` colors;
the code is a function `Fin ℓ → Fin κ`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MASTERMIND SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted mastermindSatisfiability_mem_NP :
    mastermindSatisfiabilityDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MASTERMIND SATISFIABILITY.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Stuckman and Zhang (2006), Theorem 2.1 (membership: a code
is checked against every guess; hardness: a reduction from VERTEX COVER). -/
public theorem_wanted satDec_polyManyOneRed_mastermindSatisfiability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mastermindSatisfiabilityDec

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability
