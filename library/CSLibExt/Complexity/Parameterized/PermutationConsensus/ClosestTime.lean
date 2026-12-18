/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestThreeCases
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricIdentity

/-! # Deterministic fixed-parameter time for the closest permutation problem -/

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding ClosestSearch

/-- For each of the swap, short-block-move, and block-interchange metrics, one finite-state
deterministic machine decides CLOSEST on every word within
`poly(|w|) * (d + 2)^(c * (d + 1))` steps, for a constant `c` and the encoded radius `d`.
The shifts include `d = 0,1` without changing the `O*(d^{O(d)})` bound. Unlike a decision kernel,
this assertion puts no polynomial-in-`d` bound on any reduced input. The proof here implements the
algorithms in the finite multitape model.

Source: Cunha, Sau and Souza, *On the parameterized complexity of the median and closest problems
under some permutation metrics*, doi:10.1186/s13015-024-00269-z, Theorem 5.3. -/
public theorem closest_time (m : Move)
    (hm : m = .swap ∨ m = .shortBlock ∨ m = .blockInterchange) :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w,
        let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves m) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d + 2) ^ (c * (d + 1))) :=
  closest_time_from_block_identity within_blockInterchange_identity_iff m hm

end Cslib.Complexity.PermutationConsensus
