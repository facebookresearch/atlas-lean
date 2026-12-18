# Encoding positive existential solution sets by reset VASS

In the decision procedure for positive existential arithmetic with binary reset VASS predicates, a
tuple of binary words is read in parallel. The shorter words are padded on the left with a fresh
symbol so that their least significant bits align. The encoding of a relation must accept the tuples
whose *values* satisfy it, not merely one tuple of spellings for each solution.

To expand the construction, track the binary presentations of the atomic predicates, addition and
the constant one. For conjunction and disjunction, put the two relations on common variable tracks
before combining them. For existential quantification, eliminate the quantified track while
retaining the encoding of the remaining tuple.

## Depends on

- [Numerical predicates presented by binary reset VASS](pseudo-reset-vass-predicates.md)

## Proof depends on

- [Effective closure operations for reset VASS languages](reset-vass-closure.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §4, definition of convolution, Remark 4.7 and proof of Lemma 4.9, pp. 51:7–51:8.
- R. S. Thinniyam and G. Zetzsche, [full version, arXiv:1908.04038v1](https://arxiv.org/abs/1908.04038v1), Appendix B (details for Lemma 4.8 in that version).
