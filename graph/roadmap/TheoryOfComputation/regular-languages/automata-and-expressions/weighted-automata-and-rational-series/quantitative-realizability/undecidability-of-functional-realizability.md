# Undecidability of realizability for functional Sum- and Avg-automata

For each $V\in\{\mathrm{Sum},\mathrm{Avg}\}$, Theorem 5.1 of Filiot, Gentilini and Raskin states that the [realizability problem for functional $V$-automata](functional-weighted-automata-and-quantitative.md) is undecidable. The [Ratio case of the same theorem](undecidability-of-functional-ratio-realizability.md) concerns a different weight domain.

The input is a functional $V$-automaton $A$ on a realizability arena and a nonnegative rational threshold $\nu$. Its transitions have integer weights. The question is whether there exists a controller strategy such that, against every environment strategy, the play ends in a finite word $w$ and the value of $w$ in the quantitative language of $A$ is strictly greater than $\nu$.

## Depends on

- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A proof following §5.1 needs a settled reduction from deterministic two-counter halting for the game as defined in §5. It must cover every environment strategy from the first input onward, instructions on either counter, and machines whose initial and final states coincide. The [instruction weights in the counter observers](two-counter-run-observation-gadgets.md) give local data from Figures 2–3, not a complete run simulation.

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=20), §2, pp. 5–6 (weights and functionality); §5, pp. 16–17 (game); §5.1, pp. 17–21, especially the Sum and Avg cases of Theorem 5.1, p. 20.
