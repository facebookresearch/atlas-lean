/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP
import CSLibExt.Complexity.KeyTheorems.BQPSubsetPSPACE

/-!
# BPP is contained in PSPACE

Every bounded-error probabilistic polynomial-time language is in polynomial space. The proof goes
through BQP: quantum circuits simulate the coin flips of a randomized algorithm (`BPP ⊆ BQP`), and
the acceptance probability of a quantum circuit is a sum over exponentially many paths that is
accumulated one path at a time in polynomial space (`BQP ⊆ PSPACE`).

Source:
S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009 (BPP ⊆ PSPACE).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **BPP is contained in PSPACE.** Every decision problem in BPP lies in PSPACE.

Source: S. Arora and B. Barak, Computational Complexity: A
Modern Approach, 2009 (BPP ⊆ PSPACE). -/
public theorem bpp_subset_pspace :
    BPP ⊆ PSPACE :=
  BPPSubsetBQP.bpp_subset_bqp.trans BQPSubsetPSPACE.bqp_subset_pspace

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE
