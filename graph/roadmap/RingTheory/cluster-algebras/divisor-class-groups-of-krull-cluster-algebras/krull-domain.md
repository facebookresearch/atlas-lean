# Krull domains and divisorial multiplication

Let $R$ be a nonzero commutative ring with identity and no zero divisors, with fraction field $F$. A fractional ideal is an $R$-submodule $I$ of $F$ with $dI\subseteq R$ for some $d\in F\setminus\{0\}$. For nonzero $I$ put

$$
I^{-1}=\{z\in F:zI\subseteq R\},\qquad I_v=(I^{-1})^{-1}.
$$

Call $I$ divisorial if $I=I_v$. Divisorial multiplication of nonzero divisorial fractional ideals is $I\cdot_v J=(IJ)_v$, with $R$ as the empty product.

The domain $R$ is **Krull** when both conditions hold:

- Every ascending chain of nonzero divisorial ideals contained in $R$ stabilizes.
- For each $z\in F$, if a single $c\in F\setminus\{0\}$ satisfies $cz^j\in R$ for every integer $j\ge 0$, then $z\in R$.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Embedding in the field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Multiplication dual of a nonzero fractional ideal](../../dedekind-domains/invertible-fractional-ideals/coe-inv-eq-mul-dual-submodule.md)

## Sources

- A. Garcia Elsener, P. Lampe and D. Smertnig, [*Factoriality and class groups of cluster algebras*](https://doi.org/10.1016/j.aim.2019.106858), *Advances in Mathematics* **358** (2019), 106858. Locations in [arXiv:1712.06512v3](https://arxiv.org/pdf/1712.06512v3): §1.2, pp. 6–7, including Definition 1.14.
