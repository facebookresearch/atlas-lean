/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.InteractiveProofs.Closure
import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE
import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTime
import CSLibExt.Complexity.TQBF.PSPACEHard

/-!
# IP = PSPACE (Shamir)

The interactive-proof class `IP` of `CSLibExt/Computability/Complexity/Classes.lean` equals
`PSPACE`.

* `IP ⊆ PSPACE` (`Cslib.Complexity.InteractiveProofs.ip_subset_pspace`): the acceptance count of
  an optimal prover is computed by a recursion over transcripts in polynomial space.
* `PSPACE ⊆ IP`: every problem in `PSPACE` reduces in polynomial time to TQBF
  (`Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec`), TQBF has an interactive proof
  (`Cslib.Complexity.TQBFProtocol.tqbfDec_mem_IP`, Shamir's protocol), and `IP` is closed under
  polynomial-time many-one reductions
  (`Cslib.Complexity.InteractiveProofs.mem_IP_of_polyManyOneRed`).

## References

* A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992), 869-877.
* C. Lund, L. Fortnow, H. Karloff and N. Nisan, "Algebraic methods for interactive proof
  systems", Journal of the ACM 39 (1992), 859-868.
* S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press,
  2009, Section 8.3.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.IPEqualsPSPACE

open Cslib.Complexity.Classes

/-- **IP = PSPACE (Shamir).** The class $\mathsf{IP}$ of decision problems that have
interactive proofs (a polynomial-time verifier using polynomially many rounds and random coins,
with completeness at least $2/3$ and soundness at most $1/3$ against every prover) equals the
class $\mathrm{PSPACE}$ of decision problems whose languages are decided by multi-tape Turing
machines in polynomial space.

Source: A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992),
869-877 (FOCS 1990); see also C. Lund, L. Fortnow, H. Karloff, and N. Nisan, "Algebraic
methods for interactive proof systems", Journal of the ACM 39 (1992), 859-868. -/
public theorem ip_eq_pspace :
    IP = PSPACE :=
  Set.Subset.antisymm Cslib.Complexity.InteractiveProofs.ip_subset_pspace fun L hL =>
    Cslib.Complexity.InteractiveProofs.mem_IP_of_polyManyOneRed
      (Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec L hL)
      Cslib.Complexity.TQBFProtocol.tqbfDec_mem_IP

end MetaMathlibExt.Complexity.KeyTheorems.IPEqualsPSPACE
