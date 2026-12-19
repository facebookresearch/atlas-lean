/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FILE TRANSFER SCHEDULING is NP-complete

Source:
E. G. Coffman, Jr., M. R. Garey, D. S. Johnson and A. S. LaPaugh, "Scheduling file transfers",
SIAM Journal on Computing 14(3) (1985), 744-780, doi:10.1137/0214054;
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MINIMUM FILE TRANSFER SCHEDULING (the decision version of the optimization problem stated here);
S. Nakano and T. Nishizeki, "Scheduling file transfers under port and channel constraints",
ISA '91 Algorithms, Lecture Notes in Computer Science 557 (1991), 43-51,
doi:10.1007/3-540-54945-5_48, Section 1 (restating the model of Coffman et al.).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingDefs
public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingHardness

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

/-!
# FILE TRANSFER SCHEDULING is NP-complete

INSTANCE: a file transfer graph, i.e., an undirected multigraph `G = (V, E)`, a port constraint
function `p : V → Z⁺` and a file length function `L : E → Z⁺`, and a positive integer `K`.
QUESTION: is there a file transfer schedule `s : E → N` (file `e` is transferred during the time
interval `[s(e), s(e) + L(e))`, without interruption) such that at every time `t` and at every
vertex `v` at most `p(v)` of the files incident to `v` are being transferred, and the makespan
`max_{e ∈ E} (s(e) + L(e))` is at most `K`?

Coffman, Garey, Johnson and LaPaugh introduce the problem (vertices are computer centers with
`p(v)` communication ports, edges are files to transfer between their endpoints, and "once the
transfer of a file begins it continues without interruption", as Nakano and Nishizeki restate
the model) and show the general problem NP-complete. Membership in NP: the schedule `s` is the
certificate (only the at most `2|E|` start and end times need checking).

The multigraph is a list of files `(u, v, L(e))` on the vertices `0, …, n - 1`; repeated pairs
are parallel edges (several files between the same two centers), and the endpoints are distinct.
A file of length `L(e)` started at `s(e)` occupies the `L(e)` unit time slots
`s(e), …, s(e) + L(e) - 1`, so it finishes at `s(e) + L(e)`, the quantity in the makespan
(Crescenzi and Kann print the closed interval `s(e) ≤ t ≤ s(e) + L(e)` in the port condition;
the half-open interval is the one consistent with their makespan). Start times are natural
numbers, as in Crescenzi and Kann.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states membership in `Cslib.Complexity.NP` (`fileTransferScheduling_mem_NP`), one of the
two halves of NP-completeness described in `WantedExt/README.md`. The theorem
`satDec_polyManyOneRed_fileTransferScheduling`, a polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`), is proved in the module `FileTransferSchedulingHardness` of
`CSLibExt.Complexity.NPComplete`.
-/

/-- **FILE TRANSFER SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted fileTransferScheduling_mem_NP :
    fileTransferSchedulingDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
