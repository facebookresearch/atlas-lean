# Soundness and completeness of finitely-valued resolution

For any finite truth-value set $V$ with $|V| \ge 2$, a set $\mathcal{C}$ of universally closed, equality-free first-order signed clauses is unsatisfiable over all $V$-interpretations if and only if the empty clause $\square$ is derivable from $\mathcal{C}$ using binary signed resolution and signed factoring.

Formally, write $\mathcal{C} \vdash_{\mathrm{SR}} C$ if the signed clause $C$ is derivable from $\mathcal{C}$ by finitely many applications of variable renaming, binary signed resolution, and signed factoring. Then:

1. **Soundness**: every $V$-interpretation satisfying all clauses in $\mathcal{C}$ also satisfies every clause $C$ with $\mathcal{C} \vdash_{\mathrm{SR}} C$; in particular, if $\mathcal{C} \vdash_{\mathrm{SR}} \square$, then $\mathcal{C}$ has no $V$-model.
2. **Refutational completeness**: if $\mathcal{C}$ has no $V$-model, then there exists a finite derivation $\mathcal{C} \vdash_{\mathrm{SR}} \square$.

In the degenerate case $\mathcal{C} = \emptyset$, every $V$-interpretation is a model and $\square$ is not derivable; if $\square \in \mathcal{C}$, the zero-step derivation witnesses completeness immediately. The proof establishes Herbrand's theorem for finite truth-value domains, proves ground completeness via finite $V$-branching semantic trees (where binary resolution steps are chosen so that the sign on a chosen pivot atom strictly shrinks, until it is empty), and lifts ground refutations to first-order derivations via most general unifiers and signed factoring.

## Depends on

- [Signed clauses and many-valued resolution](signed-clauses-and-many-valued-resolution.md)

## Proof depends on

- [Signed clauses and many-valued resolution](signed-clauses-and-many-valued-resolution.md)
- [Herbrand models suffice for clause sets](../../automated-deduction/herbrand-models-suffice-for-clause-sets.md)

## Sources

- M. Baaz and C. G. Fermüller, "Resolution-Based Theorem Proving for Many-Valued Logics", *Journal of Symbolic Computation* 19(4), 1995, pp. 353–391, [DOI 10.1006/jsco.1995.1022](https://doi.org/10.1006/jsco.1995.1022), Theorems 3.7 and 4.4.
- R. Hähnle, *Automated Deduction in Multiple-Valued Logics*, Oxford University Press, 1993, [Oxford University Press](https://global.oup.com/academic/product/automated-deduction-in-multiple-valued-logics-9780198539896), Chapter 3.
