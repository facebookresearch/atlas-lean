/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING WITH DEADLINES AND SET-UP TIMES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS6] SEQUENCING WITH DEADLINES
AND SET-UP TIMES;
J. Bruno and P. Downey, "Complexity of task sequencing with deadlines, set-up times and
changeover costs", SIAM Journal on Computing 7 (1978), 393-404, doi:10.1137/0207031.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

/-!
# SEQUENCING WITH DEADLINES AND SET-UP TIMES is NP-complete

INSTANCE: a set `C` of "compilers", a set `T` of tasks, for each `t ∈ T` a length
`l(t) ∈ ℤ⁺`, a deadline `d(t) ∈ ℤ⁺` and a compiler `k(t) ∈ C`, and for each `c ∈ C` a
"set-up time" `l(c) ∈ ℤ₀⁺`. QUESTION: is there a one-processor schedule `σ` for `T` that meets
all the task deadlines and that satisfies the additional constraint that, whenever two tasks
`t` and `t'` with `σ(t) < σ(t')` are scheduled "consecutively" (no other task `t''` has
`σ(t) < σ(t'') < σ(t')`) and have different compilers (`k(t) ≠ k(t')`), then
`σ(t') ≥ σ(t) + l(t) + l(k(t'))`?

A one-processor schedule (Garey and Johnson, [SS1]) is a one-to-one function `σ : T → ℤ₀⁺`
with `σ(t) > σ(t')` implying `σ(t) ≥ σ(t') + l(t')`; it meets the deadlines when
`σ(t) + l(t) ≤ d(t)` for every task. The compilers are `0, …, |C| - 1`, one per listed set-up
time, and the tasks are `Fin n`, one per listed triple `(l(t), d(t), k(t))`. Binary encoding
of all numbers (Garey and Johnson record that strong NP-completeness is open).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SEQUENCING WITH DEADLINES AND SET-UP TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted sequencingWithDeadlinesAndSetUpTimes_mem_NP :
    sequencingWithDeadlinesAndSetUpTimesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS6]; Bruno and Downey (1978).
-/
public theorem_wanted satDec_polyManyOneRed_sequencingWithDeadlinesAndSetUpTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingWithDeadlinesAndSetUpTimesDec

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
