# Infinitude of a reset VASS language is undecidable

Given a reset VASS over a finite alphabet, it is undecidable whether its language contains
infinitely many distinct words.

## Proof idea

For a system with $n\ge 1$ counters, the reduction erases the input labels. From each state an
empty-word edge leaves counter 1 unchanged and jumps to a fresh, sole final state. There, reading
one $a$ decrements a chosen positive counter. The resulting machine accepts $a^m$ exactly when some
reachable configuration of the original system has counter sum at least $m$. Thus the new unary
language is finite exactly when the original system is bounded.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of reset VASS is undecidable](reset-vass-boundedness.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Problem 2.6 and Lemma 4.4, pp. 51:4 and 51:6.
