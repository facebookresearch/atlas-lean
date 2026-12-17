# Endpoint square integrability persists across spectral parameters

Let $I=(a,b)$ with $-\infty\le a<b\le\infty$, and let $q:I\to\mathbb R$ be Lebesgue integrable on every compact subinterval of $I$. Fix an endpoint $e\in\{a,b\}$. Square integrability near $e$ means membership in $L^2((a,c),dx)$ if $e=a$, or $L^2((c,b),dx)$ if $e=b$, for some $c\in I$. A solution is a differentiable function $u:I\to\mathbb C$ such that $u$ and its pointwise derivative $u'$ are absolutely continuous on every compact subinterval of $I$ and the differential equation holds Lebesgue-almost everywhere on $I$. Suppose that for some $z_0\in\mathbb C$ there are two solutions $u_1,u_2$ of $-u''+qu=z_0u$ that are square integrable near $e$ and satisfy $u_1u_2'-u_1'u_2=1$ on $I$. Then for every $z\in\mathbb C$, every solution of $-u''+qu=zu$ is square integrable near $e$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Variation of constants for the Schrödinger equation](schrodinger-variation-of-constants.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.2, proof of Theorem 9.9, pp. 227–228 (spectral-parameter independence for unit coefficients); https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
