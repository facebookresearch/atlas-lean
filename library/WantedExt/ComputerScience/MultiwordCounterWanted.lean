/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MultiwordCounter
import Batteries.Util.ProofWanted

/-!
# Building a multiword counter on the word RAM

The target concerns multiply-add and construction. The separate `run_scan` and
`decrement_loopCount` theorems in `MultiwordCounter.Decrement` handle decrement and zero
testing on the same layout, without assuming this target.
-/

namespace Cslib.Computability.Machines.WordRAM.MultiwordCounter

/-- **Word-RAM multiply-add and loop-counter construction.** There are fixed finite programs
and a natural constant `C` with both properties below.

* For every addressable array holding `N` in `ℓ` little-endian binary digits, one per word,
  with length in registers 0 and 1, word operands `a,b` in registers 2 and 3 and room for
  the result, `mulAdd` replaces the counter by `a*N+b`. With `L = ℓ + ⌈log₂(a+b+1)⌉ + 1`,
  the output uses at most `L` digits and the call takes at most `C*L` instructions.
* There are logarithmically bounded widths and addressable memory sizes accommodating the
  input at every length. For every natural `n` supplied as a word followed by `n` zero words,
  `init` prepares an empty counter. Controlled by `next` after each call, at most `C*(n+1)`
  calls of the same `mulAdd` build $\lceil(3n+1)(4/3)^n\rceil$ at its binary length. Setup,
  operand generation, calls and branch tests together cost at most `C*(n+1)^2` instructions.

Source: *Multiword counters on the word RAM*, multiply-add and loop-count clauses.
The register layout and instruction accounting specify the target here, not a claim
about the details of either reference.

Source: [D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*
(3rd ed., §4.3.1)][knuth1997seminumerical] (not read; unverified).

Source: [U. Schöning, *A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems*
(FOCS 1999, pp. 410–414)][schoening1999probabilistic] (not read; unverified). -/
public theorem_wanted exists_multiplyAdds_buildsLoopCount :
    ∃ (mulAdd init next : List Instruction) (C : ℕ),
      MultiplyAdds mulAdd C ∧ BuildsLoopCount init next mulAdd C

end Cslib.Computability.Machines.WordRAM.MultiwordCounter
