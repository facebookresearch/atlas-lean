# The binary weighted word game is undecidable

Given finite sets of weighted words for the two players and an initial word $w$ in the free group on two generators, no algorithm decides whether Attacker can force $(\varepsilon,0)$ from $(w,0)$. Here $\varepsilon$ is the group identity. A move appends its word on the right and adds its integer weight; Defender moves first. The construction uses only Defender moves of weight zero and a nonidentity initial word.

## Proof idea

In the reduction, Defender supplies input letters one at a time. Attacker appends a dummy symbol while waiting for a prefix with an accepting computation. Attacker then simulates that finite computation backwards, canceling the recorded letters and accumulating the transition weights. New letters supplied during the simulation can be canceled as they arrive. A finishing move turns an accepting configuration of weight zero into the target. Encoding the finite group alphabet on two generators preserves these cancellations.

## Depends on

- [The weighted word game](weighted-word-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality for loop-free nine-state integer weighted automata](loop-free-weighted-automaton-universality.md)
- [Encoding a finite group alphabet with two generators](binary-encoding-of-a-free-group.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.1, Theorem 7 and its proof; compare [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.1, Theorem 6 and Appendix B.
