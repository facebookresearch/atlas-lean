# Initializing the sandpile tape with finitely many chips

The time-zero row of Cairns's periodic tape circuit has one cube for each $x\in\mathbb Z$, but the input to the sandpile is a **finite** list of chip additions. The machine starts with its head at zero in state $q_0$ on a tape $T_0$ that is blank except at finitely many positions.

The initialization to account for has three parts: the state wires at zero must record the head state $h(q_0,T_0(0))$; at every other position they must record the tape symbol $T_0(x)$ without a head; and no bit may have both of its wires set. Cairns describes setting an interval containing zero and all the nonblank positions directly, and using two chains of OR gates to write blanks along the two infinite tails.

An expansion should specify the finite additions and the two boundary triggers, and check that the directly written states and both blank tails agree on the entire time-zero row. The periodic arrangement must depend only on the machine, not on the input tape.

## Depends on

- [The periodic tape circuit in a cubic sandpile](periodic-tape-circuit.md)
- [Finite data for a periodic-plus-finite sandpile](periodic-plus-finite-sandpile.md)

## Proof depends on

None.

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §§3.1, 3.2.4 and the last paragraph of §3.2.5 (initial tape, blank tails and which data vary with the input).
