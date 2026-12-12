# Counting the generator positions outside the coset tree

Suppose $G$ has a generating list of length $m$ and $H$ has finite index $n$ in $G$. Trace right multiplication by each listed generator from each of the $n$ right cosets. Choose representatives starting at the identity coset, using one transition to reach each new coset. On discarding those $n-1$ defining transitions, the number of remaining Schreier generator positions is $nm-(n-1)$.

## Expansion

Statement prerequisites:

- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Right Cosets](../../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md)
- [Schreier Rep](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)
- [Schreier Factor](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)

Proof prerequisites:

- [Schreier generators from a finite right transversal](generation-by-schreier-factors.md): Hulpke uses Lemma I.16 in Algorithm I.17 to identify the subgroup generators whose positions Note I.19 counts (§I.4, pp. 8–10).

## Sources

Source: A. Hulpke, [*Notes on Computational Group Theory*](https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf), Spring 2010, §I.4, Note I.19, p. 10; §III.8, paragraph identifying the nonredundant index pairs before Theorem III.30, p. 82.
