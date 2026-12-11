# A Skolem set of positive lower density for nondegenerate simple recurrences

An integer linear recurrence sequence is **simple** if the characteristic polynomial of its minimal-order recurrence has no repeated roots. Here its characteristic roots are assumed nonzero, and **nondegenerate** means that no quotient of distinct characteristic roots is a root of unity. There exists a [Skolem set](universal-skolem-set-definition.md) $S$ for the class of nonzero, nondegenerate simple integer linear recurrence sequences with nonzero characteristic roots such that

$$\liminf_{N\to\infty}\frac{\#(S\cap\{1,\ldots,N\})}{N}>0.$$

The effective bound applies to zeros with indices in this fixed set $S$. This statement does not treat degenerate recurrences or decide whether there is a zero anywhere in $\mathbb N$. The identically zero input can be handled separately because $S$ is infinite.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

State the set $S$ of Section 3. For a given index, account for the finite search over possible parameters and the membership conditions. Apply Proposition 4 to bound the zero indices in $S$ for a nonzero, nondegenerate simple input, then check the finitely many indices up to the bound. Use Theorem 7 for positive lower density of the same set. The effective reduction for degenerate inputs is not part of this statement.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1 for the definitions of simple and nondegenerate recurrences, Section 3 for $S$, Section 4 Proposition 4 for the exact effective bound on nondegenerate simple inputs, and Section 5 Theorem 7 for the density of $S$.
