# The quotient-adjoining ring and its factorization value

**Definition (Conidis–Nielsen–Tombs, §4, (4.1)–(4.3), pp. 4–5).** Fix a field $F$ and an ordinal $\alpha$, and set $\lambda=\omega^\alpha$, using ordinal exponentiation. The construction defines a domain $R$ together with a value $\varphi$ on its nonzero elements. Start with the polynomial ring $R_0=F[x_{\{\beta\},0}:0<\beta<\lambda]$ on independent variables. For a nonconstant polynomial $f$, let $\operatorname{Sub}(f)$ be the union of the first-index sets of the variables occurring in its monomials with nonzero coefficient.

At each stage, set $\varphi(c)=0$ for $c\in F\setminus\{0\}$. For a factorization $f=c p_1\cdots p_m$ into a nonzero scalar and prime factors, counted with multiplicity, set $\varphi(f)=\varphi(p_1)\oplus\cdots\oplus\varphi(p_m)$. Here $\oplus$ is the Hessenberg sum, obtained by adding coefficients at matching exponents in Cantor normal form. At stage zero every prime $p$ has value $\max\operatorname{Sub}(p)$.

Given $R_i$ and its value function, form $R_{i+1}$ by adjoining independent variables $x_{\{\beta\},i+1}$ for $0<\beta<\lambda$, and one independent variable $q=y_{T,i+1,n,d}$ for each pair of nonzero elements $n,d\in R_i$ with unit greatest common divisor and $\varphi(n)\ge\varphi(d)>0$. Its first index is $T=\operatorname{Sub}(n)\cup\operatorname{Sub}(d)\cup\{0\}$. The polynomial $n-qd$ is prime: it is primitive and linear in $q$. Its associates are called special primes with corresponding variable $q$, and they receive the value

$$
\varphi(n-qd)=\max\{\gamma\in T:\gamma<\varphi(d)\}.
$$

This maximum exists because the set is finite and contains $0$. Primes that are not special receive $\max\operatorname{Sub}(p)$ as before. The factorization rule extends the earlier values, and the special-prime rule uses the denominator value from the preceding stage.

Put $R_\infty=\bigcup_{i<\omega}R_i$ and $U=\{f\in R_\infty\setminus\{0\}:\varphi(f)=0\}$. Take $R=U^{-1}R_\infty$ and set $\varphi(f/u)=\varphi(f)$ for $f\ne0$ and $u\in U$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md)
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Localization preserves unique factorization of the multiplicative monoid](../../criteria-for-unique-factorization/localization-preserves-factorization.md)
- Conidis–Nielsen–Tombs, §2, p. 2, for the Hessenberg sum; §4, immediately after (4.2), p. 4, for unique factorization in the polynomial rings.

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in arXiv:1703.02631v2: §2, p. 2, for the Hessenberg sum; §4, (4.1)–(4.3) and the recursion and localization before Lemma 4.4, pp. 4–5.
