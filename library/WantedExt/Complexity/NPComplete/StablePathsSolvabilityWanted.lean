/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Solvability of the stable paths problem is NP-complete

Source:
T. G. Griffin, F. B. Shepherd and G. Wilfong, "The stable paths problem and interdomain
routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243, Section V.A, Theorem V.1
(membership in NP by guessing and checking a path assignment; NP-hardness by a reduction from
3-SAT built from copies of DISAGREE and BAD GADGET).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StablePathsSolvabilityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability

/-!
# Solvability of the stable paths problem is NP-complete

INSTANCE: a stable paths problem (`MathlibExt.GameTheory.StablePaths.Instance`): a finite
simple graph with a destination, permitted simple paths to the destination at the other
vertices, and positive ranks in which paths through different next hops never tie.
QUESTION: does it have a stable path assignment
(`MathlibExt.GameTheory.StablePaths.Instance.IsStable`)?

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`, as described in
`CSLibExt.Complexity.NPComplete.StablePathsSolvabilityDefs`; every permitted path is listed
with its vertices. Undecodable bitstrings, and bitstrings decoding to malformed instances, are
no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states
membership in NP and the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`). Neither is proved here.
-/

/-- **STABLE PATHS PROBLEM SOLVABILITY belongs to NP.** A yes-instance has a polynomially
bounded certificate (a path assignment) checkable in polynomial time.

Source: Griffin, Shepherd and Wilfong (2002), Theorem V.1. -/
public theorem_wanted stablePathsSolvable_mem_NP :
    stablePathsSolvableDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to STABLE PATHS PROBLEM SOLVABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

Source: Griffin, Shepherd and Wilfong (2002), Theorem V.1 (reduction from 3-SAT). -/
public theorem_wanted sat3Dec_polyManyOneRed_stablePathsSolvable :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec stablePathsSolvableDec

end MetaMathlibExt.Complexity.NPComplete.StablePathsSolvability
