# Undecidability of realizability for functional Sum-, Avg- and Ratio-automata

Let $V\in\{\mathrm{Sum},\mathrm{Avg},\mathrm{Ratio}\}$. The [realizability problem for functional $V$-automata](functional-weighted-automata-and-quantitative.md) is undecidable.

The input is a functional $V$-automaton $A$ on a realizability arena and a nonnegative rational threshold $\nu$. The question is whether there exists a controller strategy such that, against every environment strategy, the play ends with a finite word $w$ whose value in the quantitative language of $A$ is strictly greater than $\nu$.

## Depends on

- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter halting reduces to Sum and Avg realizability at threshold zero](two-counter-halting-reduces-to-realizability.md)
- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=20), §5, pp. 16–17 (game and winning condition); §5.1, Theorem 5.1, pp. 20–21.
