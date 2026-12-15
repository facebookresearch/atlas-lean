/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SignedCyclicReversal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Signed cyclic reversals: reversible pairs, the interleaving graph and greedy steps

The definitions that the statements of
`WantedExt.Biology.ComputationalBiology.SignedCyclicReversalWanted` use, for the signed cyclic
permutations of `Domains.Biology.ComputationalBiology.SignedCyclicReversal`: reversible and
homotopic pairs of consecutive labels, the interleaving graph and its non-trivial orientable
components, and one step of the Hannenhalli–Pevzner algorithm.

## References

* [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
  distance* (§2.2 and §§4.1–4.3)][fuladiDegenerateV3].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SignedCyclicReversal

namespace SignedOrder

variable {n : ℕ}

/-- Labels `j` and `j + 1` form a *reversible pair* when they have opposite signs. Labels are
`Fin n`, with `j` standing for `j + 1`; `finRotate n j` is the next label, read cyclically, so the
last label and the first also form a pair.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.1, p. 16)][fuladiDegenerateV3]. -/
def IsReversiblePair (p : SignedOrder n) (j : Fin n) : Prop :=
  p.negative j ≠ p.negative (finRotate n j)

/-- Labels `j` and `j + 1` are *homotopic*: both positive and adjacent in the increasing order
`j, j + 1`, or both negative and adjacent in the decreasing order `-(j + 1), -j`, with positions
read cyclically. For two consecutive labels this is the source's homotopy, lying in a common
trivial block.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§2.2, p. 10)][fuladiDegenerateV3]. -/
def IsHomotopicPair (p : SignedOrder n) (j : Fin n) : Prop :=
  (p.negative j = false ∧ p.negative (finRotate n j) = false ∧
      finRotate n (p.order.symm j) = p.order.symm (finRotate n j)) ∨
    (p.negative j = true ∧ p.negative (finRotate n j) = true ∧
      finRotate n (p.order.symm (finRotate n j)) = p.order.symm j)

/-- The *interleaving graph* `L_π`. Its vertices are the corners `(j, j + 1)`, one for each label
`j`. In the doubled cyclic arrangement `π*` of the `2n` symbols `j^l, j^r`, a positive entry `j` at
position `t` puts `j^l` at position `2t` and `j^r` at `2t + 1`, and a negative entry puts them the
other way round. Two distinct corners `(j, j + 1)` and `(k, k + 1)` are adjacent when the
intervals from `j^r` to `(j + 1)^l` and from `k^r` to `(k + 1)^l` interleave in `π*`: exactly one
end of the second lies in the cyclic interval of `π*` from `j^r` to `(j + 1)^l`.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.3, p. 18)][fuladiDegenerateV3]. -/
def interleavingGraph (p : SignedOrder n) : SimpleGraph (Fin n) :=
  let pos : Fin n → Bool → ℕ := fun j right =>
    2 * (p.order.symm j).val + if right = p.negative j then 0 else 1
  let onArc : ℕ → ℕ → ℕ → Prop := fun a b x =>
    (x + 2 * n - a) % (2 * n) ≤ (b + 2 * n - a) % (2 * n)
  SimpleGraph.fromRel fun j k =>
    ¬ (onArc (pos j true) (pos (finRotate n j) false) (pos k true) ↔
      onArc (pos j true) (pos (finRotate n j) false) (pos (finRotate n k) false))

/-- The interleaving graph `L_π` has a *non-trivial orientable connected component*: a connected
component with at least two corners, none of which is a reversible pair.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.3, p. 18)][fuladiDegenerateV3]. -/
def HasNontrivialOrientableComponent (p : SignedOrder n) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ p.interleavingGraph.Reachable j k ∧
    ∀ m, p.interleavingGraph.Reachable j m → ¬ p.IsReversiblePair m

/-- One step of the Hannenhalli–Pevzner algorithm: `q` comes from `p` by a signed cyclic reversal
that makes the labels of a reversible pair `(j, j + 1)` homotopic, for a pair of maximal *score*.
The score of a reversible pair is the number of reversible pairs after such a reversal, which, the
source notes, does not depend on which of the possible reversals is used.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.2, p. 17)][fuladiDegenerateV3]. -/
def IsGreedyStep (p q : SignedOrder n) : Prop :=
  ∃ j, p.IsReversiblePair j ∧ p.ReversalStep q ∧ q.IsHomotopicPair j ∧
    ∀ j' q', p.IsReversiblePair j' → p.ReversalStep q' → q'.IsHomotopicPair j' →
      Nat.card {m // q'.IsReversiblePair m} ≤ Nat.card {m // q.IsReversiblePair m}

end SignedOrder

end WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
