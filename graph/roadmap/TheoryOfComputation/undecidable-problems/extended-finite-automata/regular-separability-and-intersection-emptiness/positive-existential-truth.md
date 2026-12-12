# Decidability of positive existential arithmetic with pseudo-reset predicates

Consider sentences over $\mathbb N$ whose terms are built from variables, the constant $1$ and
addition. The atoms are inequalities $t_1\le t_2$ and membership tests $P(x)$, where each $P$ is
given by the binary values of words accepted by a supplied reset VASS. From these atoms one may form
conjunctions, disjunctions and existential quantifications. There is an algorithm deciding whether
any such sentence is true.

## Proof idea

The proof constructs a reset VASS for binary tuples satisfying a formula. Truth of an existential
sentence then amounts to nonemptiness of the corresponding language. The positive connectives use
closure under intersection and union; no complementation of a reset VASS is required.

## Depends on

- [Numerical predicates presented by binary reset VASS](pseudo-reset-vass-predicates.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding positive existential solution sets by reset VASS](binary-solution-encodings.md)
- [Emptiness of a reset VASS language is decidable](reset-vass-emptiness.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Definition 4.8 and Lemma 4.9, p. 51:8.
