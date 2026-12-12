# One step of tape-state propagation in a sandpile

Let $x\in\mathbb Z$ and $t\ge 1$. In Cairns's periodic tape circuit, suppose the three predecessor cubes at positions $x-1,x,x+1$ in row $t-1$ eventually encode the three corresponding states of a running Turing machine. A square's state records its symbol and, only if the head is there, the machine state. Suppose none of the three contains a head in a final state. Then the cube at $(x,t)$ eventually encodes the state of square $x$ after the next machine transition.

## Proof sketch

The three bit patterns enable exactly one of the cube's AND gates. Every other gate tests at least one wire that did not turn on. The enabled gate sets the output bits for the new center square, including the head state if a neighboring head moves onto it. This applies inductively from a correctly initialized row. No gate matches a triple containing a final head state: after such a state appears, the cubes strictly to its future in its forward light cone remain undecided.

## Depends on

- [The periodic tape circuit in a cubic sandpile](periodic-tape-circuit.md)

## Proof depends on

- [One-shot fuse circuits](one-shot-fuse-circuits.md)

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §§3.2.2–3.2.3 and Figures 9–10 (matching gate, induction and forward light cone).
