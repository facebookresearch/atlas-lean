# Finiteness and Kodaira-type bounds for local Tamagawa numbers

Every local Tamagawa number $c_p$ of an elliptic curve $E/\mathbb{Q}$ is a positive integer, equals $1$ at every prime of good reduction, equals $v_p(\Delta_{\min})$ for split multiplicative reduction, lies in $\{1, 2\}$ for nonsplit multiplicative reduction, and satisfies $c_p \le 4$ for additive reduction.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with minimal discriminant $\Delta_{\min}(E) \ne 0$, and let $p$ be a rational prime. Then the local Tamagawa number $c_p = [E(\mathbb{Q}_p) : E^0(\mathbb{Q}_p)]$ is a finite positive integer satisfying:

1. if $E$ has good reduction at $p$ (Kodaira type $I_0$, equivalently $p \nmid \Delta_{\min}(E)$), then $c_p = 1$; in particular, $c_p = 1$ for all but finitely many primes $p$, so the global Tamagawa product $\prod_p c_p$ is a well-defined positive integer;
2. if $E$ has split multiplicative reduction of Kodaira type $I_n$ ($n = v_p(\Delta_{\min}(E)) \ge 1$), then $c_p = n$;
3. if $E$ has nonsplit multiplicative reduction of Kodaira type $I_n$ ($n = v_p(\Delta_{\min}(E)) \ge 1$), then $c_p = 1$ if $n$ is odd and $c_p = 2$ if $n$ is even;
4. if $E$ has additive reduction at $p$ (Kodaira types $II, III, IV, I_n^*, II^*, III^*, IV^*$), then $c_p \in \{1, 2, 3, 4\}$.

## Proof sketch

By the identification $c_p = |\Phi_p(\mathbb{F}_p)|$ and the Kodaira–Néron classification of the geometric component group $\Phi_{\bar{\mathbb{F}}_p}$, good reduction ($I_0$) has trivial component group so $c_p = 1$. Since $\Delta_{\min}(E) \in \mathbb{Z} \setminus \{0\}$ has only finitely many prime divisors, $c_p = 1$ for almost all $p$. In the multiplicative case $I_n$, $\Phi_{\bar{\mathbb{F}}_p} \cong \mathbb{Z}/n\mathbb{Z}$, with $\operatorname{Frob}_p$ acting trivially in the split case (giving $c_p = n$) and by negation in the nonsplit case (whose fixed subgroup has order $\gcd(2, n) \in \{1, 2\}$). In every additive Kodaira type, $|\Phi_{\bar{\mathbb{F}}_p}| \le 4$, so $c_p = |\Phi_p(\mathbb{F}_p)| \le 4$.

## Depends on

- [Local Tamagawa number of an elliptic curve](local-tamagawa-number.md), for the local Tamagawa number $c_p$
- [Kodaira–Néron classification of special fibers and Tate's algorithm](kodaira-neron-reduction-classification.md), for the Kodaira–Néron classification of reduction types and component groups
- [Minimal discriminant of an elliptic curve over a number field](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/minimal-discriminant.md), for $\Delta_{\min}(E)$

## Proof depends on

- [Local Tamagawa number of an elliptic curve](local-tamagawa-number.md), for $c_p = |\Phi_p(\mathbb{F}_p)|$
- [Kodaira–Néron classification of special fibers and Tate's algorithm](kodaira-neron-reduction-classification.md), for the structure of $\Phi_{\bar{\mathbb{F}}_p}$ in each Kodaira type
- [Minimal discriminant of an elliptic curve over a number field](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/minimal-discriminant.md), for finiteness of the set of primes dividing $\Delta_{\min}(E)$

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VII, Theorem VII.6.1, p. 200, and Appendix C, Table 15.1, p. 448.
- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter IV, §9, Corollary IV.9.2 and Theorem IV.9.4, pp. 363–368.
