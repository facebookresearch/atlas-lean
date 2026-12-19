# Transferring all-shared game hardness to order-free synthesis

Fix the population restriction $(\{0\},\{0\},\mathbb N)$: all processes are shared, and their number, possibly zero, is chosen before play. The synthesis question takes a partitioned action alphabet and a first-order sentence using same-process equivalence but neither order nor successor. It asks whether, for some such population, System can make every fair compatible execution satisfy the sentence.

The synthesis conclusion of Bérard, Bollig, Lehaut and Sznajder’s Theorem 17 uses two proof inputs. One must establish undecidability of the all-shared vector-game problem; the other must translate each **game into a sentence** effectively, preserving its winning triples. A translation only from sentences to games does not supply the reduction used here.

## Depends on

- [Parameterized synthesis and winning populations](winning-populations-and-synthesis.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The all-shared vector-game reduction from counter-machine halting](shared-vector-game-counter-encoding.md)
- [Strategy correspondence between order-free synthesis and vector games](strategy-correspondence.md)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §4.2, Lemma 11 (game-to-sentence direction), and §5, Theorem 17.
