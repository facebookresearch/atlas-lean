/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import Domains.Biology.Phylogenetics.NetworkCherryPicking
public import WantedExt.Biology.TreeChildHybridizationWanted

/-!
# Tree-child network hybridization via cherry picking (wanted)

Janssen, Jones and Murakami characterize, through tree-child sequences, the finite sets of
tree-child networks on common taxa for which some tree-child network displays every member, and
compute the least reticulation number of such a network, `h_tc`, as the least weight of a
tree-child sequence that reduces every network of the set. Every tree-child sequence that reduces
a tree-child network contains each of its reticulated cherries, so two networks with opposite
reticulated cherries have no common displaying tree-child network. A branching algorithm finds a
displaying tree-child network of reticulation number at most `k` in time
`O((8k)^k · poly(|X|, |𝒩|))`, with `|𝒩|` read as the size of the input.

## Implementation notes

* Networks are finite arc sets with the root name `ρ`, in the conventions of
  `Domains.Biology.Phylogenetics.NetworkCherryPicking`; all networks of a statement share `ρ`. The
  vertex type is infinite, so that a displaying network has names for its vertices.
* `h_tc(𝒩) ≤ k` says that some tree-child network on the taxa `X`, whose reticulation number is
  at most `k`, displays every network of `𝒩`. The displaying network must
  have the taxa `X`: with more leaves, sets that are not tree-child compatible could be displayed
  (the source's Fig. 2). The sequences are on `X` as well, as in the source's weight.
* The algorithm of item 3 is stated for one fixed program of the addition/subtraction RAM of
  `Cslib.Decidability` (as `WantedExt.Biology.TreeChildHybridizationWanted` does for trees), with
  networks on natural-number vertices given as lists of arcs. The source states its time bound
  as `poly(|X|, |𝒩|)` without fixing a machine model or an input encoding. Here the polynomial is
  in `|X|` and the size of the input: the number of networks and the total length of their lists
  of arcs.

## References

* [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
  (Lemma 3, p. 5; Lemmas 4 and 5, pp. 5–6; Theorem 1, p. 9)][janssen2019combining]
-/

@[expose] public section

namespace WantedExt.Biology.NetworkHybridizationCherryPickingWanted

open Domains.Biology.Phylogenetics.NetworkCherryPicking Cslib.Decidability

/-- **Words of a list of arcs.** The list of natural numbers made of the length of a list of
arcs, followed by the two endpoints of each arc in order.

Source: introduced here. -/
def encodeArcs (A : List (ℕ × ℕ)) : List ℕ :=
  A.length :: WantedExt.Biology.TreeChildHybridizationWanted.encodePairs A

/-- **Input words.** For a root $\rho$, a list $\mathcal N$ of networks given as lists of arcs and
a parameter $k$, the input words are $\rho$, $k$ and the number of networks, followed by the words
of each network's list of arcs (`encodeArcs`) in turn.

Source: introduced here. -/
def encodeInput (ρ : ℕ) (𝒩 : List (List (ℕ × ℕ))) (k : ℕ) : List ℕ :=
  [ρ, k, 𝒩.length] ++ 𝒩.flatMap encodeArcs

/-- **Tree-child network hybridization via cherry-picking sequences.** Networks are finite sets of
arcs between vertex names of a type $V$ with decidable equality (an infinite type in item 1), with
the root $\rho$, whose leaves are named by their taxa. A network $M$ displays a network $N$ when $N$
is obtained from $M$ by deleting reticulation arcs, removing leaves (and vertices left without
children), suppressing vertices with one parent and one child, and contracting arcs, up to renaming
the other vertices (`Displays`). Let $X$ be a set of taxa and $\mathcal N$ a nonempty finite set of
tree-child networks whose leaves are the taxa of $X$.

1. Some tree-child network on $X$ displays every network of $\mathcal N$ if and only if a single
   tree-child sequence $S$ on $X$ reduces every network of $\mathcal N$ to the same one-leaf tree.
   Moreover, for every $k$, some tree-child network on $X$ whose reticulation number is at most
   $k$ displays every network of $\mathcal N$ if and only if some such sequence has weight
   $w(S) = |S| - |X| + 1$ at most $k$; that is, the least reticulation number
   $h_{\mathrm{tc}}(\mathcal N)$ of a tree-child network on $X$ that displays every network of
   $\mathcal N$ equals the least weight of such a sequence.
2. For every reticulated cherry $(x, y)$ of a tree-child network $N$, every tree-child sequence
   that reduces $N$ to a one-leaf tree contains the pair $(x, y)$. Also, two tree-child networks
   on the same taxa, one with the reticulated cherry $(x, y)$ and the other with $(y, x)$, are not
   both displayed by any tree-child network on those taxa.
3. There are a program of the addition/subtraction RAM and constants $C$ and $d$ such that the
   following holds for every nonempty list $\mathcal N$ of tree-child networks on $X$ on
   natural-number vertices, each given as a list of its arcs (repetitions allowed), and every
   $k$. On the input words of $\rho$, $\mathcal N$ and $k$ (`encodeInput`), the program halts
   within $C \cdot (8k)^k \cdot (|X| + n + m + 1)^d$ steps, with $0^0 = 1$, where $n$ is the
   number of networks and $m$ the total length of their lists of arcs. It ends with accumulator
   $1$ exactly when a tree-child network on $X$ whose reticulation number is at most $k$ displays
   every network of $\mathcal N$, and then outputs the arcs of such a network (`Outputs`,
   `encodeArcs`); otherwise it ends with accumulator $0$.

The source states the bound of item 3 as $(8k)^k$ times a polynomial in $|X|$ and $|\mathcal N|$,
without a machine model or an input encoding; $|\mathcal N|$ is read here as the size of the
input, as for the fixed-parameter-tractable running time that the source claims (abstract, p. 1;
Section 4, p. 6).

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Lemma 3, p. 5, for item 1, with Definition 7, p. 5, for tree-child compatibility; Lemmas 4 and 5,
pp. 5–6, for item 2; Theorem 1, p. 9, with the procedures TreeChildSequence and
TreeChildNetwork, p. 10, for item 3)][janssen2019combining]. -/
theorem_wanted treeChildNetworkHybridization_cherryPicking :
    -- Item 1 (the source's Lemma 3).
    (∀ {V : Type} [DecidableEq V] [Infinite V] (ρ : V) (X : Finset V)
      (𝒩 : Finset (Finset (V × V))), 𝒩.Nonempty →
      (∀ N ∈ 𝒩, IsNetwork ρ N ∧ leaves N = X ∧ IsTreeChild ρ N) →
      ((∃ M, IsNetwork ρ M ∧ leaves M = X ∧ IsTreeChild ρ M ∧ ∀ N ∈ 𝒩, Displays ρ M N) ↔
        ∃ (S : List (V × V)) (x : V), IsTreeChildSequence S ∧ (∀ p ∈ S, p.1 ∈ X ∧ p.2 ∈ X) ∧
          ∀ N ∈ 𝒩, reduceSeq N S = {(ρ, x)}) ∧
      ∀ k : ℕ,
        (∃ M, IsNetwork ρ M ∧ leaves M = X ∧ IsTreeChild ρ M ∧ (∀ N ∈ 𝒩, Displays ρ M N) ∧
          reticulationNumber M ≤ k) ↔
        ∃ (S : List (V × V)) (x : V), IsTreeChildSequence S ∧ (∀ p ∈ S, p.1 ∈ X ∧ p.2 ∈ X) ∧
          (∀ N ∈ 𝒩, reduceSeq N S = {(ρ, x)}) ∧ weight X S ≤ k) ∧
    -- Item 2 (the source's Lemmas 4 and 5).
    (∀ {V : Type} [DecidableEq V] (ρ : V) (N : Finset (V × V)) (S : List (V × V)) (x y z : V),
      IsNetwork ρ N → IsTreeChild ρ N → IsReticulatedCherry N x y → IsTreeChildSequence S →
      reduceSeq N S = {(ρ, z)} → (x, y) ∈ S) ∧
    (∀ {V : Type} [DecidableEq V] (ρ : V) (X : Finset V) (N₁ N₂ : Finset (V × V)) (x y : V),
      IsNetwork ρ N₁ → leaves N₁ = X → IsTreeChild ρ N₁ →
      IsNetwork ρ N₂ → leaves N₂ = X → IsTreeChild ρ N₂ →
      IsReticulatedCherry N₁ x y → IsReticulatedCherry N₂ y x →
      ¬ ∃ M, IsNetwork ρ M ∧ leaves M = X ∧ IsTreeChild ρ M ∧ Displays ρ M N₁ ∧ Displays ρ M N₂) ∧
    -- Item 3 (the source's Theorem 1).
    (∃ (prog : List RAMInstr) (C d : ℕ), ∀ (ρ : ℕ) (X : Finset ℕ) (𝒩 : List (List (ℕ × ℕ)))
      (k : ℕ), 𝒩 ≠ [] →
      (∀ N ∈ 𝒩, IsNetwork ρ N.toFinset ∧ leaves N.toFinset = X ∧ IsTreeChild ρ N.toFinset) →
      ∃ steps : ℕ,
        steps ≤ C * (8 * k) ^ k * (X.card + 𝒩.length + (𝒩.map List.length).sum + 1) ^ d ∧
        let s := ramExecN prog steps (ramInit (encodeInput ρ 𝒩 k))
        prog.length ≤ s.pc ∧ (s.acc = 0 ∨ s.acc = 1) ∧
        (s.acc = 1 ↔ ∃ M, IsNetwork ρ M ∧ leaves M = X ∧ IsTreeChild ρ M ∧
          (∀ N ∈ 𝒩, Displays ρ M N.toFinset) ∧ reticulationNumber M ≤ k) ∧
        (s.acc = 1 → ∃ A : List (ℕ × ℕ), A.Nodup ∧ IsNetwork ρ A.toFinset ∧
          leaves A.toFinset = X ∧ IsTreeChild ρ A.toFinset ∧
          (∀ N ∈ 𝒩, Displays ρ A.toFinset N.toFinset) ∧ reticulationNumber A.toFinset ≤ k ∧
          WantedExt.Biology.TreeChildHybridizationWanted.Outputs s (encodeArcs A)))

end WantedExt.Biology.NetworkHybridizationCherryPickingWanted
