/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Nat.Log
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Probability.EulerianHittingTime

/-!
# Estimating endpoint probabilities on Eulerian digraphs

The target concerns a fixed starting vertex, not a uniform initial distribution. We sum
`EulerianHitting.pathMass` over sequences of arrivals, testing only the last vertex of the
trajectory including the start. This also covers walks of length zero.
-/

namespace Cslib.Complexity

open MetaMathlibExt.BitstringEncoding MathlibExt.Probability.EulerianHitting

/-- **Eulerian random-walk estimation in deterministic near-logarithmic space.**
For every pair of natural exponents $a,b$, one finite-state deterministic multitape machine
works for all directed graphs with equal in- and outdegree at each vertex, including undirected
graphs represented by opposite arcs. Outgoing lists record every arc, including loops and
parallel arcs. The walk chooses a uniform outgoing arc at each step and stays put at an
isolated vertex.

Let $N$ be the bit length of the encoded tuple of outgoing lists in vertex order, start $u$,
target $v$ and step count $t$, with binary natural numbers and the standard list and pair
framing. For $t \le N^a$ the machine halts with a binary integer $z$ between $0$ and $N^b$
such that $z/N^b$ differs from the probability of being at $v$ after $t$ steps from $u$ by
at most $1/N^b$. It uses at most $C L (1+\lfloor\log_2 L\rfloor)^d$ work cells, where
$L=1+\lfloor\log_2 N\rfloor$ and $C,d$ are independent of the input.

Source: ATLAS roadmap `af_daca920a8e2ad58b72462f05`, opening estimate, attributed there to
[A. Ahmadinejad, J. Kelner, J. Murtagh, J. Peebles, A. Sidford and S. Vadhan,
*High-precision Estimation of Random Walks in Small Space*
(FOCS 2020)][ahmadinejad2020walks] (not read; unverified). -/
public theorem_wanted eulerianWalkProbability_nearLogSpace (a b : ℕ) :
    ∃ (C d k : ℕ) (State : Type) (_ : Finite State) (M : _root_.Turing.MultiTapeTM k Bool State),
      ∀ (n : ℕ) (adj : Fin n → List (Fin n)) (u v : Fin n) (t : ℕ),
        (∀ i, (adj i).length = ∑ j, (adj j).count i) →
        let input := bitEncode (List.ofFn (fun i => (adj i).map Fin.val), u.val, v.val, t)
        let N := input.length
        let L := 1 + Nat.log 2 N
        let m := fun i j => (if (adj i).isEmpty then [i] else adj i).count j
        let p := ∑ w : Fin t → Fin n,
          if (Fin.cons u w : Fin (t + 1) → Fin n) (Fin.last t) = v then pathMass m u t w else 0
        t ≤ N ^ a →
          M.RunsInSpace input (C * L * (1 + Nat.log 2 L) ^ d) ∧
          ∃ z : ℕ, z ≤ N ^ b ∧ M.Computes input (bitEncode z) ∧
            |(z : ℝ) / (N : ℝ) ^ b - p| ≤ 1 / (N : ℝ) ^ b

end Cslib.Complexity
