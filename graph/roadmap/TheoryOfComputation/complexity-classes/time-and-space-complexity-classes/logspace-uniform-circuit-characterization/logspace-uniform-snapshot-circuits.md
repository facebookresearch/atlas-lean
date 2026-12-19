# Logspace-uniform circuits from machine snapshots

Let $M$ be a fixed deterministic machine in the textbook multitape model
that decides a language $L\subseteq\{0,1\}^*$. Suppose all runs of length-$n$
inputs end at a common step $S(n)$, bounded by a polynomial in $n$; suppose
$S(n)$ and the position of each head at every step up to $S(n)$ can be
computed in logarithmic work space from $1^n$ and the binary step index
(where needed). The final control state records acceptance.

There is a logspace-uniform family of circuits $(C_n)_{n\ge 0}$ in the
adjacency-matrix sense, of size $O(n+S(n)+1)$, such that
$C_n(x)=1$ if and only if $x\in L$, for every $x\in\{0,1\}^n$. The circuit
can be numbered in topological order. It has one constant-size block per
snapshot, plus a constant-size final test for an accepting snapshot.

## Proof sketch

Encode the state and the symbols currently read by all heads using a fixed
number of bits. Each block can also expose the symbols its transition
writes and its next state; these are fixed Boolean functions of that
snapshot. The next block takes its state from the previous transition and
each read/write symbol from the write at the last strictly earlier visit by
that tape's head to the same cell. On a first visit it uses the initial cell
symbol. For the read-only input tape, it uses the corresponding input bit,
start marker or blank. There are only a constant number of such dependencies
per block. Testing acceptance from the final snapshot takes a fixed circuit.

Fix the size and internal numbering of each block, with separate buffer
vertices where two input slots might use the same wire source. For a
read/write cell, a backward scan of step indices with the head-position
query finds its last visit or determines that there is none. The scan only
keeps counters and positions of logarithmic length. This lets the generator
compute the labels and wiring of the blocks without retaining the snapshots
or the description.

## Depends on

- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.3.1, pp. 47–49 (snapshots), and
  [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009), pp. 109–110
  (Theorem 6.6 and the uniformity observation), p. 112 (Theorem 6.15);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  proof sketches of Theorems 2.10 and 6.7.
