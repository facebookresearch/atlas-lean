/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPROCESSOR SCHEDULING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING
(transformation from PARTITION, Section 3.2.1);
M. R. Garey and D. S. Johnson, ""Strong" NP-completeness results: motivation, examples, and
implications", Journal of the ACM 25 (1978), 499-508, doi:10.1145/322077.322090;
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingDefs
public import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

/-!
# MULTIPROCESSOR SCHEDULING is NP-complete

INSTANCE: a set `T` of tasks, a number `m ∈ ℤ⁺` of processors, a length `l(t) ∈ ℤ⁺` for each
`t ∈ T`, and a deadline `D ∈ ℤ⁺`. QUESTION: is there an `m`-processor schedule for `T` that
meets the overall deadline `D`, i.e., a function `σ : T → ℤ₀⁺` such that, for all `u ≥ 0`, the
number of tasks `t ∈ T` for which `σ(t) ≤ u < σ(t) + l(t)` is no more than `m` and such that,
for all `t ∈ T`, `σ(t) + l(t) ≤ D`?

The tasks are `Fin n`, one per listed length. Binary encoding of all numbers (the problem is
NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
PARTITION (`MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec`), one of the two halves of
NP-completeness described in `WantedExt/README.md`. The theorem `multiprocessorScheduling_mem_NP`,
membership in `Cslib.Complexity.NP`, is proved in the module `MultiprocessorScheduling` of
`CSLibExt.Complexity.NPComplete`.
-/

/-- **PARTITION reduces to MULTIPROCESSOR SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8]; Garey and Johnson (1978);
Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 3(a). -/
public theorem_wanted partitionDec_polyManyOneRed_multiprocessorScheduling :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec multiprocessorSchedulingDec

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
