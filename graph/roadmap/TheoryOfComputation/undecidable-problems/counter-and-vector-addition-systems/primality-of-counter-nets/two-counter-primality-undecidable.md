# Primality is undecidable for two-counter nets

No algorithm decides primality for all two-counter nets. A two-counter net $\mathcal A$ is prime if its language $L(\mathcal A)$ is not a finite intersection of languages of one-counter nets. Both the input net and the possible factors may be nondeterministic.

## Depends on

- [Counter nets](counter-nets.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The separator construction many-one reduces **non-containment** to primality: given one-counter nets $\mathcal A,\mathcal B$, its output $\mathcal C$ is prime exactly when $L(\mathcal A)\not\subseteq L(\mathcal B)$ (§5, footnote 5 and Figure 3). A decider for non-containment would decide containment by negating its answer.

- [Language containment for one-counter nets is undecidable](one-counter-language-containment.md)
- [The separator construction for two one-counter nets](separator-construction.md)
- [Containment makes the second counter unnecessary](containment-case.md)
- [Non-containment makes the separator net prime](non-containment-case.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related result

[Dimension-minimality is undecidable for two-counter nets](two-counter-dimension-minimality-undecidable.md) concerns a single equivalent one-counter net rather than a finite intersection.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §3, Definition 1, p. 233, and §5, Theorem 2 (primality), pp. 242–243.
