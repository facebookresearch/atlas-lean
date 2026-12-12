# Effective closure operations for reset VASS languages

From two reset VASS over the same finite alphabet accepting $K$ and $L$, one can construct reset
VASS for $K\cup L$ and $K\cap L$. Given a reset VASS for $K$ and a finite transducer for a rational
transduction $T$ on its input alphabet, one can construct a reset VASS accepting the image $T(K)$.

## Proof idea

For intersection, the product keeps separate banks of counters. After separating letter reads from
counter operations, it synchronizes the reads and allows either component to take its own empty-word
steps. For transduction, the product synchronizes the VASS with the transducer on their common word
and emits the transducer's output.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Rational relations and transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Lemma 4.3, p. 51:6.
- R. S. Thinniyam and G. Zetzsche, [full version, arXiv:1908.04038v1](https://arxiv.org/abs/1908.04038v1), Appendix A (product constructions for Lemma 4.3).
