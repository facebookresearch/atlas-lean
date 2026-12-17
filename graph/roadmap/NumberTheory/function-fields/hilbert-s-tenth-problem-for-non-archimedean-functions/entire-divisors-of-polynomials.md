# Entire divisors of nonzero polynomials are polynomials

Let $R$ be a nonzero commutative ring with identity, no zero divisors, and characteristic $p$ for a prime $p$. Give $R$ a possibly trivial absolute value $|\cdot|:R\to\mathbb R_{\ge0}$ that vanishes exactly at zero, satisfies $|1|=1$ and $|ab|=|a||b|$, and obeys $|a+b|\le\max(|a|,|b|)$. Let $\mathcal A_R$ be the subring of $R[[t]]$ consisting of series $\sum_{n\ge0}c_nt^n$ for which $|c_n|r^n\to0$ as $n\to\infty$ for every real $r>0$. If $0\ne P\in R[t]$ and $h\in\mathcal A_R$ satisfies $P=hg$ for some $g\in\mathcal A_R$, then $h\in R[t]$, meaning that only finitely many coefficients of $h$ are nonzero. The coefficient ring need not be complete.

For the Gauss absolute value argument, embed $R$ isometrically into its completion $\widehat R$ for the metric $d(a,b)=|a-b|$. This completion is again an integral domain. Extending coefficients and setting the negative coefficients to zero realizes $\mathcal A_R$ as a subring of $\mathcal A_{\widehat R}(\mathbb G_m)$. Since the coefficient map is injective, finite support over $\widehat R$ implies finite support over $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Ring of analytic Laurent series on the punctured line](analytic-laurent-series-ring.md)
- [Gauss absolute values for analytic Laurent series](gauss-absolute-value-laurent-series.md)

## Sources

- Natalia Garcia-Fritz and Hector Pasten, "Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic", Journal of Number Theory 156 (2015), 368–393, doi:10.1016/j.jnt.2015.04.018; arXiv:1411.7109v1, proof of Corollary 4.2, p. 11, and its application in the proof of Theorem 5.2, p. 14.
