# EF-emptiness of closed bounded parametric timed automata is undecidable

Requiring every guard and invariant to be non-strict does not recover decidability.

**Theorem.** The EF-emptiness problem is undecidable for closed bounded PTAs. Automata, valuations and EF-emptiness are as in [parametric timed automata](parametric-timed-automata.md).

The encoding behind the bounded case uses non-strict inequalities almost everywhere; the source replaces its two strict ones by constructions whose extra behaviour at the boundary valuations cannot reach a target location.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [EF-emptiness of bounded parametric timed automata is undecidable](ef-emptiness-for-bounded-ptas-is-undecidable.md)

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); read in arXiv:2004.09171v4 ([arXiv](https://arxiv.org/abs/2004.09171v4)), which carries the journal's own header and pagination 31:1–31:41, so its numbering is the published one: Theorem 4.3 with its proof, which modifies the encoding of Theorem 4.1.
