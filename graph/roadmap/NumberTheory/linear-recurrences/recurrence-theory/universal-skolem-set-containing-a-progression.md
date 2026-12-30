# A universal Skolem set containing a progression gives decidability

Suppose a [universal Skolem set](universal-skolem-set-definition.md) $S\subseteq\mathbb N$ contains $\{a+dn:n\ge0\}$ for fixed integers $a\ge0$ and $d\ge1$. Then [the Skolem problem](the-skolem-problem.md) for all integer linear recurrence sequences is decidable.

Given an integer linear recurrence sequence $u$, define $v_{a+dn}=u_n$ and set $v_j=1$ at every other index $j$. The generating function of $v$ is

$$\frac{1}{1-z}+z^a\left(\sum_{n\ge0}u_n z^{dn}-\frac{1}{1-z^d}\right).$$

It is rational with an integer-coefficient denominator of constant term $1$. Its recurrence and initial data are computable from those of $u$, with zero coefficients added at the highest lags if the numerator degree requires a larger order. A zero of $v$ in $S$ must be at an index $a+dn$ and corresponds exactly to a zero $u_n=0$; conversely every such encoded index belongs to $S$.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

- [Presented integer linear recurrence sequences](c-finite-sequences/presented-integer-linear-recurrence.md)
- [Generating function of a decimated linear recurrence](general-conditional-sequences/decimation-generating-function.md)
- [Companion Matrix](linear-recurrences-as-observations-of-matrix-dyn/companion-matrix.md)
- [Linear recurrence sequences as observations of companion-matrix dynamics](../remaining-clauses-of-linear-recurrence-sequences-as-observed.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [Charpoly Recurrence](linear-recurrences-as-observations-of-matrix-dyn/charpoly-recurrence.md)

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1, paragraph after Definition 2 stating the arithmetic-progression implication. The generating-function reduction above gives the implication explicitly.
