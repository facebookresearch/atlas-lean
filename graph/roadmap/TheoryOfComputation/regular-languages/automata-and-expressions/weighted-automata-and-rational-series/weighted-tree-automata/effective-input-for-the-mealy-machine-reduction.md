# Effective input for the Mealy-machine reduction

Section 8 takes a ranked alphabet, a computable strong bimonoid and a bottom-up deterministic
weighted tree automaton over them as input. Here *computable* means that the carrier is a recursive
set and that addition and multiplication are computable. The simulation in §8.1 uses the state
maps of a Mealy machine, extended to fix $\infty$, as the unary transition weights of a one-state
automaton.

## Depends on

- [The prefix-function strong bimonoid](prefix-function-strong-bimonoid.md)
- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

- [Image of the one-state Mealy simulation](image-of-the-mealy-simulation.md)
- [Recognizable fibers of the Mealy simulation](recognizable-fibers-of-the-mealy-simulation.md)
- [Finite order in the one-state Mealy simulation](finite-order-property-of-the-mealy-simulation.md)

## Expansion

The outstanding obligation is to produce a computably presented weight algebra and the encoded
automaton uniformly from the finite Mealy machine. Justify the recursive carrier, equality of
represented weights, the algorithms for both operations, and the codes for the transition and root
weights. Verify that the presentation preserves the image identities of Lemma 8.2, the criterion
for recognizable fibers of Lemma 8.4 and the finite-order equivalence in the proof of Theorem 8.9.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8, p. 36 (computability convention), §8.1, pp. 36–38 (simulation and Lemma 8.2), §8.2, p. 38 (Lemma 8.4), and §8.4, p. 39 (proof of Theorem 8.9).
