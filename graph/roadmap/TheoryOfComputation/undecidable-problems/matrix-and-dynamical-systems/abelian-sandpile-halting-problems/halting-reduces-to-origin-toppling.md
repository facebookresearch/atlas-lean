# Reducing machine halting to a toppling at the origin

Let $M$ be a deterministic single-tape machine that writes and moves left or right in each nonfinal step. Its finite description gives the state and symbol sets, start state, final states, blank symbol and transition table. From that description one can effectively construct a periodic sandpile background $P_M$ on the cubic lattice $\mathbb Z^3$. The initial tape $T$ is given by integers $a\le 0\le b$ and the word $T(a),\ldots,T(b)$, with every cell outside $[a,b]$ blank. From the machine description and these finite tape data one can effectively produce a finite list of chips to add to $P_M$. The origin topples at least once in the resulting sandpile **if and only if** $M$, started at position zero on $T$, reaches a final state. The periods and the chip counts in one period box depend on $M$ alone.

## Proof sketch

The circuit simulates each tape square at each machine step. Put an alarm wire in every cube and connect the alarm wires of neighboring cubes. For each final state $f$ and tape symbol $\gamma$, an AND gate listens for the bit pattern of the head in state $f$ reading $\gamma$. Its output fires the alarm. Translate the entire arrangement so that an alarm wire passes through the origin.

If the machine enters a final state, even at step zero, the corresponding cube fires and the signal reaches the origin. If it never enters a final state, none of the alarm gates fires and the origin never topples.

## Depends on

- [Final-state halting for a write-and-move machine](write-and-move-machine-halting.md)
- [Finite data for a periodic-plus-finite sandpile](periodic-plus-finite-sandpile.md)
- [Vertex prediction](vertex-prediction.md)

## Proof depends on

- [Initializing the sandpile tape with finitely many chips](finite-input-for-the-tape-circuit.md)
- [One step of tape-state propagation in a sandpile](tape-state-propagation.md)

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §§3.1–3.2, especially the last paragraph of §3.2.5, and §4, proof of Theorem 2 (alarm wiring, translation and both directions of the reduction).
