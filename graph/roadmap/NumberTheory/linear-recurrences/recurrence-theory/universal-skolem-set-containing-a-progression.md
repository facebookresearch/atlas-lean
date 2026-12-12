# A universal Skolem set containing a progression gives decidability

Suppose a [universal Skolem set](universal-skolem-set-definition.md) $S\subseteq\mathbb N$ contains $\{a+dn:n\ge0\}$ for fixed integers $a\ge0$ and $d\ge1$. Then [the Skolem problem](the-skolem-problem.md) for all integer linear recurrence sequences is decidable.

Given an integer linear recurrence sequence $u$, define $v_{a+dn}=u_n$ and set $v_j=1$ at every other index $j$. The generating function of $v$ is

$$\frac{1}{1-z}+z^a\left(\sum_{n\ge0}u_n z^{dn}-\frac{1}{1-z^d}\right).$$

It is rational with an integer-coefficient denominator of constant term $1$. Its recurrence and initial data are computable from those of $u$, with zero coefficients added at the highest lags if the numerator degree requires a larger order. A zero of $v$ in $S$ must be at an index $a+dn$ and corresponds exactly to a zero $u_n=0$; conversely every such encoded index belongs to $S$.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

Derive the rational generating function of $u$ by multiplying the recurrence by powers of $z$ and matching coefficients. Clear the denominators in the displayed function, choose an order at least their degree and strictly above the numerator degree, and extract an integer recurrence and finite initial data for $v$. Apply the decision procedure for the fixed set $S$. No effective procedure to find $a,d$ from a description of $S$ is required: the progression parameters are fixed.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1, paragraph after Definition 2 stating the arithmetic-progression implication. The generating-function reduction above gives the implication explicitly.
