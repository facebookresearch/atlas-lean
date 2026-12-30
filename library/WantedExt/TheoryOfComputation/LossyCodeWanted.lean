/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.LossyCode

/-!
# Counting solutions of LossyCode and bounding the resulting classes

The two bounds use different models of computation. The general statement uses indexed
output bits and predicates on encoded pairs. The polynomial-time statement uses the
multi-tape language class for the lower bound and polynomial-time verifiers for the upper
bound, as in the corresponding ATLAS definitions of $\mathsf{P}$ and $\mathsf{ZPP}$.

Source: ATLAS roadmap, *The lossy coding problem LossyCode and the classes LOSSY[C]*,
opening paragraph and the two inclusion chains.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity

/-- **Counting LossyCode solutions.** For a valid pair $(E,D)$ whose compressor has $k$
outputs, the image of $D \circ E$ on $(k+1)$-bit words has at most $2^k$ elements. At least
half of the $2^{k+1}$ words differ from their reconstruction and there is a solution,
including when the compressed string is empty. Validity restricts the claim to instances
of the search problem; the length of the compressor output alone suffices for counting. -/
public theorem_wanted LossyCode.Instance.solution_bounds (I : LossyCode.Instance) (_hI : I.Valid) :
    let m := I.1.2.length + 1
    Set.ncard (Set.range fun z : Fin m → Bool => I.2.eval (I.1.eval (List.ofFn z))) ≤
        2 ^ I.1.2.length ∧
      2 ^ m ≤ 2 * Set.ncard {z : Fin m → Bool | I.IsSolution (List.ofFn z)} ∧
      ∃ z, I.IsSolution z

/-- **Bounds for $\mathsf{LOSSY}[C]$.** For any decision class $C$ closed under the
compositions in `LossyCode.Closed`, every problem in $C$ reduces to LossyCode with both the
reduction and circuit evaluation in $C$. Every problem so reducible admits a zero-error
procedure in $C$: each possible answer has a test that never certifies a wrong answer and
certifies a correct one with probability at least $1/2$ using polynomially many fair coins. -/
public theorem_wanted lossyIn_bounds (C : DecisionComplexityClass) (hC : LossyCode.Closed C) :
    C ⊆ lossyIn C ∧ lossyIn C ⊆ ClassOperators.ZP C

/-- **Polynomial-time bounds for LOSSY.** Every decision problem whose language belongs to
multi-tape $\mathsf{P}$ has a polynomial-time reduction to LossyCode. Every decision problem
with such a reduction belongs to $\mathsf{ZPP} = \mathsf{RP} \cap \mathsf{coRP}$. -/
public theorem_wanted lossy_bounds :
    {L | Classes.langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.P} ⊆ LOSSY ∧ LOSSY ⊆ Classes.ZPP

end Cslib.Complexity
