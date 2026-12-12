# EF-universality of parametric timed automata is undecidable

No algorithm decides whether every parameter valuation lets a parametric timed automaton reach a target location, even
for bounded automata with three parametric clocks and two rational-valued parameters.

**Theorem.** The EF-universality problem is undecidable for bounded PTAs and for PTAs: no algorithm decides, given a PTA
$\mathcal{A}$ (bounded or not) and a set of target locations, whether for every parameter valuation $v$ some run of
$v(\mathcal{A})$ reaches a target location, with PTAs and valuations as in
[parametric timed automata](parametric-timed-automata.md).

## Remarks

The source's claims beyond the statement above. Theorem 4.12 proves the stronger statement for bounded *integer-points PTAs* (PTAs in which every reachable symbolic state contains a point with integer clock and parameter values) with at least three parametric clocks and two rational-valued parameters, a class for which the source shows EF-emptiness to be decidable (Section 3, introduction; Section 4.3); Corollary 4.13 deduces the statement above for integer-points PTAs, bounded PTAs and PTAs. The source notes that EF and AG are dual properties, so that EF-emptiness and AG-universality are dual (Section 2).

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of two-counter machines is undecidable](../../../equivalence-of-models/counter-machines/boundedness-of-two-counter-machines-is-undecidable.md)

## Sources

- É. André, D. Lime, O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022). Numbering of the version read, arXiv:2004.09171v4: Theorem 4.12 (bounded integer-points PTAs) and Corollary 4.13 (integer-points PTAs, bounded PTAs and PTAs).
