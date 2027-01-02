# The infinity problem for reset VASS languages is undecidable

**Lemma.** There is no algorithm that, given a reset VASS with final-state acceptance, decides whether its accepted language contains infinitely many distinct words. This remains true when the input alphabet is a fixed one-letter alphabet $\{a\}$.

## Depends on

- [Reset vector addition systems with final-state acceptance](reset-vector-addition-systems.md)

## Proof depends on

- Undecidability of reset VASS boundedness, due to Dufourd, Finkel, and Schnoebelen, as stated in Section 4 of the source (reference [15]). Here boundedness means that one natural number bounds the sum of the counters at every configuration reachable from the initial state with all counters zero, regardless of final states.

## Proof

Given a reset VASS $V$ with $d$ counters, replace every original edge label by the empty word. Add a fresh sole final state $s$ and a counter-neutral empty-word edge into $s$ from every original state. At $s$, add a loop consuming $a$ and decrementing counter $i$ for each $1\leq i\leq d$. A dummy counter fixed at zero can be added first if needed for the neutral edges; it does not change boundedness.

The new machine accepts $a^m$, for $m\in\mathbb N$, exactly when the original system can reach a configuration whose counter sum is at least $m$. A run can first reach that configuration without consuming input and then consume one $a$ for each decrement. Conversely, once the run enters $s$, each consumed letter decreases the sum by one, so the entering sum bounds the length it can consume. The language is therefore finite exactly when $V$ is bounded. An algorithm for language infinity would decide boundedness by reversing its answer.

## Sources

- R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019, [published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51). ArXiv:1908.04038v1, Problem 2.6, the definition of boundedness before Lemma 4.4, and Lemma 4.4.
