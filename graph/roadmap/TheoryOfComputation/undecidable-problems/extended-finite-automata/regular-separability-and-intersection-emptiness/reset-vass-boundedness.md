# Boundedness of reset VASS is undecidable

A reset VASS with $n$ counters is bounded if there exists $B\in\mathbb N$ such that
$x_1+\cdots+x_n\le B$ in every configuration $(q,x_1,\ldots,x_n)$ reachable from its initial state
with all counters zero. Reachability here allows any input word and any control state, not just a
final state. No algorithm decides, given a reset VASS, whether it is bounded.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The boundedness reduction for nets with reset arcs](reset-boundedness-reduction.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §4, definition of boundedness and attribution to Dufourd, Finkel and Schnoebelen immediately before Lemma 4.4, p. 51:6.
- C. Dufourd, A. Finkel and Ph. Schnoebelen, [“Reset Nets Between Decidability and Undecidability”](https://doi.org/10.1007/BFb0055044), ICALP 1998, LNCS 1443, pp. 103–115, §5 (boundedness for reset nets).
