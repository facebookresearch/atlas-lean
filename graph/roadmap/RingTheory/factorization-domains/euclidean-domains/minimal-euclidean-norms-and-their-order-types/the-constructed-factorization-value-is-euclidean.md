# The constructed factorization value is a Euclidean norm

**Lemma (Conidis–Nielsen–Tombs, §4, Lemma 4.4, p. 5).** Fix a field and an ordinal, and let $R$ and $\varphi$ be the associated quotient-adjoining ring and factorization value. For every $n,d\in R$ with $d\ne0$ and $d$ not dividing $n$, there is a quotient $q\in R$ such that the nonzero remainder $n-qd$ has $\varphi(n-qd)<\varphi(d)$.

## Depends on

- [The quotient-adjoining ring and its factorization value](quotient-adjoining-ring-and-its-factorization-value.md)

## Proof depends on

- [Localization preserves unique factorization of the multiplicative monoid](../../criteria-for-unique-factorization/localization-preserves-factorization.md)

Multiplying the numerator or denominator by a unit does not change its value or the existence of a smaller remainder. Choose representatives in the polynomial union with no prime factors of value zero. If $\varphi(n)<\varphi(d)$, use $q=0$. Otherwise write $n=gn'$ and $d=gd'$ after extracting a greatest common divisor $g$. The reduced denominator $d'$ is not a unit and has positive value. Comparing the two factorization values and removing the common Hessenberg summand $\varphi(g)$ gives $\varphi(n')\ge\varphi(d')$. At a stage containing both elements, the reduced pair therefore qualifies for an adjoined quotient $q$. Its special remainder has value below $\varphi(d')$. Restoring the factor $g$ adds the same Hessenberg summand to both sides and preserves the strict inequality.

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in arXiv:1703.02631v2: §4, Lemma 4.4 and (4.5)–(4.6), p. 5.
