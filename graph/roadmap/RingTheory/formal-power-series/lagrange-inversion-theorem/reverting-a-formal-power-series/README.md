# Reverting a formal power series

Reversion asks for an inverse under substitution, whose identity is $X$. It is different from taking a reciprocal under multiplication, whose identity is $1$. In this topic $[X^n]F$ denotes the coefficient of degree $n$ in $F$, and $P(Q(X))$ means that $Q$ is substituted for $X$ in $P$.

For $P\in R[[X]]$ with invertible linear coefficient $u$, write $Q_P$ for its recursively constructed reversion series. Its construction uses $q_0=0$ and $q_1=u^{-1}$. For $n\ge 2$, form $B_{n-1}=\sum_{j<n}q_jX^j$ and take $q_n=-u^{-1}[X^n]P(B_{n-1})$. Thus the coefficient construction makes sense even before imposing a condition on $P(0)$.

## From the coefficients to a right inverse

- [The linear coefficient of the reversion series](linear-coefficient.md)
- [Substituting the constructed reverse into a series](a-right-inverse.md)

## Recognizing an inverse

- [An admissible right inverse equals the constructed reverse](uniqueness-of-a-right-inverse.md)
- [An admissible right inverse is also a left inverse](the-other-composition.md)

## Related results

- [Lagrange–Bürmann formula from the fixed-point equation alone](../fps-lagrange-burmann-coeff.md), a coefficient formula rather than an inverse-existence assertion.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, pp. 9–10, for the group of series of order one over a field. Its proof constructs a reverse by comparing coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [coefficient recursion and its associated series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L442-L456), for the displayed recursion over a commutative ring.
