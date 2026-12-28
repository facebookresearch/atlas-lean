/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import WantedExt.ComputerScience.GraphIsomorphismQuasipolynomialWanted

/-!
# Graph isomorphism in polynomial time

We reuse `GraphCode` and `encodePair` from the quasipolynomial-time statement and take `P`
in the deterministic multitape model. For two graphs on $n$ vertices, `encodePair` stores two
$n^2$-bit matrices and two self-delimiting copies of $n$. Thus a polynomial bound in the
input length is polynomial in $n$ and conversely.
-/

@[expose] public section

namespace Cslib.Turing.MultiTapeTM.Classes

open MathlibExt.ComputerScience.GraphIsomorphismQuasipolynomialWanted

/-- **Graph isomorphism in polynomial time.** Is there a deterministic multitape Turing machine
that halts in polynomial time on every bit string and accepts exactly the encodings of pairs
of isomorphic finite simple undirected graphs? Each graph is encoded by its vertex count and
its adjacency matrix in row-major order. The counts must agree, say at $n \ge 0$, and some
permutation of `Fin n` must carry the first matrix to the second by permuting rows and columns
together. Malformed inputs are rejected. -/
public theorem_wanted graph_isomorphism_mem_P :
    {w : List Bool | ∃ G H : GraphCode, w = encodePair (G, H) ∧ Isomorphic G H} ∈ P

end Cslib.Turing.MultiTapeTM.Classes
