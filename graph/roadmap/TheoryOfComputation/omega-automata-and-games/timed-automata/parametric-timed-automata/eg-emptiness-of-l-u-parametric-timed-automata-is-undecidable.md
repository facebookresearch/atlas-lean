# EG-emptiness of L/U parametric timed automata is undecidable

No algorithm decides whether some parameter valuation gives an L/U parametric timed automaton a maximal run that stays in
a given set of locations, already with four clocks and three parameters.

**Theorem.** The EG-emptiness problem is undecidable for L/U-PTAs with at least $4$ clocks and $3$ parameters: no algorithm
decides, given such an automaton $\mathcal{A}$ and a set $T$ of locations, whether the set of parameter valuations $v$ such
that some maximal run of $v(\mathcal{A})$ stays in $T$ is empty. Automata, maximal runs and EG-emptiness are as in
[parametric timed automata](parametric-timed-automata.md).

## Remarks

The source's claims beyond the statement above.

- Theorem 5.11: “The EG-emptiness problem is undecidable for open bounded L/U-PTAs, with at least 4 clocks and 4 parameters.”
- Corollary 5.15: “The EG-emptiness problem is undecidable for PTAs with at least 4 clocks and 2 parameters.”
- Theorem 5.10: “The EG-emptiness problem is decidable for closed bounded L/U-PTAs.”
- Section 2: “Note that EF and AG are dual properties, and so are AF and EG. In our parametric setting this implies that, for instance, EF-emptiness and AG-universality are dual, and so are AF-emptiness and EG-universality.”

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- É. André, D. Lime, O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022). Numbering of the version read, arXiv:2004.09171v4: Theorem 5.13 (L/U-PTAs), Theorem 5.11 (open bounded L/U-PTAs), Corollary 5.15 (PTAs) and Theorem 5.10 (the decidable closed bounded case).
