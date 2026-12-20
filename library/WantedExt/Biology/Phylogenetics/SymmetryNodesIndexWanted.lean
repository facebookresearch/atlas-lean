/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM.Storage
public import Domains.Biology.Phylogenetics.SymmetryNodesIndex

/-!
# Computing the symmetry nodes index in linear time and space

Kersting and Fischer state that the symmetry nodes index of a rooted binary tree with $n$ leaves
can be computed in time and memory $O(n)$ (Theorem 3.1 of the arXiv version read here). This
module states that bound as a target for the unit-cost real RAM
`Cslib.Computability.RealExpRAM`, with the input `Cost.input` of
`Domains.Biology.Phylogenetics.SymmetryNodesIndex` (the number of leaves and the edge matrix of a
drawing of the tree), the output condition `Cost.Outputs` (the index at word $0$) and the memory
words `Cslib.Computability.RealExpRAM.usedWords` that the run reads or writes. One instruction
costs one step, including exact real arithmetic, comparison and indexed memory access, and one
word holds one real number, whatever the size of the numbers involved: these are counts of
instructions and of words, not of bits.

## References

* [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new balance
  index and its extremal properties*][kersting2021symmetrynodes], arXiv version 2, the version read
  here.
* [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes --- a new balance
  index and its extremal properties*, Mathematical Biosciences 341 (2021), 108690 (not read;
  unverified)][kersting2021symmetrynodesMB], the published version.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.SymmetryNodesIndex

open Cslib.Computability MathlibExt.Biology.Phylogenetics.TreeCount

/-- **The symmetry nodes index in linear time and space** (Kersting and Fischer). A rooted binary
tree here is taken up to isomorphism, without leaf labels and with unordered children, and its
symmetry nodes index $\mathrm{SNI}(T)$ is the number of its internal vertices whose two maximal
pendant subtrees do not have the same shape. The unit-cost real RAM has memory words indexed by
$\mathbb N$ holding real numbers, and instructions that load a natural-number literal, read and
write through a word holding a natural number, add, subtract, multiply, divide, take the
exponential, branch on a comparison $\le$ and halt; each executed instruction costs one step,
whatever the size of the numbers involved, and the memory that a run uses is the set of the words
that its executed instructions read or write.

There are a program of this machine and constants $C$ and $D$ such that, for every $n$ and every
planar rooted binary tree $t$ without leaf labels with $n$ leaves, the program started at
instruction $0$ on the memory `Cost.input t` halts within $C n$ executed instructions, the final
halt included, with $\mathrm{SNI}(T)$ at word $0$, where $T$ is the tree that $t$ draws, and this
run reads or writes at most $D n$ memory words. That memory holds $n$ at word $0$, the $2n - 2$
edges of $t$, with its vertices numbered $1, \dots, 2n - 1$ in preorder, at the words $w$ with
$1 \le w \le 4n - 4$ (none when $n = 1$), and $0$ elsewhere; it holds no depths, subtree sizes or
labels of shapes. The source states the bound without fixing a machine model.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Theorem 3.1, p. 5; Appendix, "Complexity of
calculating SNI": Algorithm 1, p. 18, Proposition 3.2, p. 19, and Corollary 3.3, Algorithm 2 and
the proof of Theorem 3.1, p. 20)][kersting2021symmetrynodes], arXiv version 2; published as
[S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes --- a new balance
index and its extremal properties*, Mathematical Biosciences 341 (2021), 108690 (not read;
unverified)][kersting2021symmetrynodesMB]. -/
public theorem_wanted symmetryNodesIndex_linear_time_and_space :
    ∃ (code : List RealExpRAM.Instruction) (C D : ℕ), ∀ (n : ℕ) (t : PlaneTree Unit),
      t.leaves.card = n →
        (∃ mem, RealExpRAM.run code (C * n) 0 (Cost.input t) = some mem ∧ Cost.Outputs t mem) ∧
        (RealExpRAM.usedWords code (C * n) 0 (Cost.input t)).card ≤ D * n

end Domains.Biology.Phylogenetics.SymmetryNodesIndex
