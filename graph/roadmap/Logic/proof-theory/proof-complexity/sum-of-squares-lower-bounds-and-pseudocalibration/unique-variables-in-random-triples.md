# Unique variables in small families of random triples

Fix a real $\Delta>0$. For $n\ge3$ choose $m=\lfloor\Delta n\rfloor$ independent uniform triples of distinct elements of $\{1,\ldots,n\}$. Ignore order within a triple but retain the clause indices, even when two triples coincide. Put

$$
C=e^{11/4}(7/4)^3(1+\Delta),\qquad a=(2C)^{-4}.
$$

With probability tending to one as $n\to\infty$, every set of $s$ indices with $1\le s\le\lfloor an\rfloor$ has at least $s/2$ variables that belong to exactly one of its triples. Occurrences outside the selected indices do not count.

## Depends on

- [Random constraint instances](random-csp-refutation.md): only the variable triples are used.

## Proof depends on

- [Upper bound on a binomial coefficient](../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/choose-le-exp-mul-div-pow.md)

## Expansion

Check the source for the sampling convention. Bound the number of distinct variables in a violating family before summing the probabilities over its possible sizes.

## Sources

- G. Schoenebeck, "Linear level Lasserre lower bounds for certain k-CSPs", FOCS (2008). The formulation and constants are derived in the contributing change.
