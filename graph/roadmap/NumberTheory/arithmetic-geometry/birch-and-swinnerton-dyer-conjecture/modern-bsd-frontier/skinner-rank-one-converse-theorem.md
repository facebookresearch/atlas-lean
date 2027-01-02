# Skinner's rank-one converse to Gross–Zagier–Kolyvagin

For a semistable elliptic curve $E/\mathbb{Q}$ having nonsplit multiplicative reduction at an odd prime or split multiplicative reduction at two odd primes, $\operatorname{rk} E(\mathbb{Q}) = 1$ and finiteness of $\text{Ш}(E/\mathbb{Q})$ imply $\operatorname{ord}_{s = 1} L(E, s) = 1$.

Let $E$ be a semistable elliptic curve over $\mathbb{Q}$ such that either $E$ has nonsplit multiplicative reduction at at least one odd prime or $E$ has split multiplicative reduction at at least two odd primes. If $\operatorname{rk} E(\mathbb{Q}) = 1$ and the Shafarevich–Tate group $\text{Ш}(E/\mathbb{Q})$ is finite, then $L(E, s)$ has a simple zero at $s = 1$:

$$
\operatorname{ord}_{s = 1} L(E, s) = 1.
$$

## Expansion

Decompose the proof following Skinner (2020, *Ann. of Math.* 191, 329–354, Theorem A' and Theorem B):

- choice of an auxiliary prime $p \ge 5$ of good ordinary reduction with irreducible $\bar{\rho}_{E, p}$ and an imaginary quadratic field $K$ of odd discriminant $D$ such that $L(E^K, 1) \ne 0$, both $2$ and $p$ split in $K$. In the nonsplit branch arrange ramification of $\bar{\rho}_{E,p}$ at an odd prime dividing $(D,N_E)$, nonsplit multiplicative reduction at the common primes, and splitting of the other conductor primes in $K$. In the alternative branch, take the two odd primes of split multiplicative reduction inert in $K$, with residual ramification at an odd prime not split in $K$, and the other conductor primes split in $K$ (Theorem B, conditions (a)–(d)). Split multiplicative reduction of $E$ at a prime is not splitting of that prime in $K$;
- verification of condition (e) of Theorem B: $\dim_{\mathbb{Q}_p} H^1_f(K, V_p(E)) = 1$ and injectivity of the localization map from $H^1_f(K, V_p(E))$ to $\prod_{v \mid p} H^1_f(K_v, V_p(E))$ (using $\operatorname{rk} E(\mathbb{Q}) = 1$ and finite $\text{Ш}(E/\mathbb{Q})$ for the $\mathbb{Q}$-part, together with $L(E^K, 1) \ne 0$ giving $H^1_f(\mathbb{Q}, V_p(E^K)) = 0$ via Gross–Zagier–Kolyvagin or Kato);
- proof of Theorem B via the anticyclotomic Iwasawa theory of $V_p(E)$ over $K$ and the Bertolini–Darmon–Prasanna formula relating the value of a $p$-adic $L$-function to the formal logarithm of a Heegner point (without requiring nondegeneracy of $p$-adic heights), showing the Heegner point $y_K$ is non-torsion and concluding $\operatorname{ord}_{s = 1} L(E, s) = 1$ by Gross–Zagier–Zhang.

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q}) = 1$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for finiteness of $\text{Ш}(E/\mathbb{Q})$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for $\operatorname{ord}_{s=1} L(E, s) = 1$

## Proof depends on

- [Skinner–Urban Iwasawa main conjecture for GL_2 and rank-zero converse](skinner-urban-iwasawa-main-conjecture-and-rank-zero-converse.md), for the Iwasawa main conjecture input
- [Nonvanishing of quadratic twists at the central point](../../../zeta-l-functions/nonvanishing-of-quadratic-twists-at-the-central-point.md), choosing $K$ with $L(E^K, 1) \ne 0$
- [Gross–Zagier–Kolyvagin theorem for analytic rank at most one](../rank-zero-and-rank-one-bsd/gross-zagier-kolyvagin-rank-zero-and-sha.md), ensuring finite Selmer group for the twist $E^K$ when $L(E^K, 1) \ne 0$
- [Gross–Zagier–Zhang formula: when the Heegner point has infinite order](../../gross-zagier-zhang-formula.md), linking non-torsion Heegner points to $L'(E/K, 1) \ne 0$

## Sources

- Christopher Skinner, [*A converse to a theorem of Gross, Zagier, and Kolyvagin*](https://doi.org/10.4007/annals.2020.191.2.1), Ann. of Math. 191 (2020), 329–354, Theorem A, Theorem A', and Theorem B, pp. 330–331.
