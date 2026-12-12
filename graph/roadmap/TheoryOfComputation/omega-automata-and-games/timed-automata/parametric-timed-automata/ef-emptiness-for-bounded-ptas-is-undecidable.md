# EF-emptiness of bounded parametric timed automata is undecidable

No algorithm decides whether some parameter valuation lets a parametric timed automaton reach a target location, even when every parameter ranges over a bounded interval.

**Theorem.** The EF-emptiness problem is undecidable for bounded PTAs: no algorithm decides, given a bounded PTA $\mathcal{A}$ and a set of target locations, whether the set of parameter valuations $v$ within the bounds for which some run of $v(\mathcal{A})$ reaches a target location is empty. Automata, valuations and EF-emptiness are as in [parametric timed automata](parametric-timed-automata.md).

The encoding uses three clocks and one parameter, which can be bounded by $[0, 1]$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The proof reduces the halting problem of a two-counter machine. Each machine state becomes a location, and the counter values are encoded by three clocks and one parameter $a$, so that two of the clocks read $1 - a c_1$ and $1 - a c_2$ whenever the third is $0$; gadgets implement increment and the combined zero-test and decrement. A valuation simulates the machine faithfully as long as $a$ is small enough for the counter values reached, so a target location is reachable for some valuation exactly when the machine halts. The gadgets are given in the source's figures, so this breakdown does not state them; a page for the encoding and a page for that equivalence would complete it.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); read in arXiv:2004.09171v4 ([arXiv](https://arxiv.org/abs/2004.09171v4)), which carries the journal's own header and pagination 31:1–31:41, so its numbering is the published one: Theorem 4.1 with its proof.
