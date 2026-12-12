# Information aggregation implies social indeterminacy

Every sequence $(G_k)$ of strong simple games with asymptotically complete aggregation of information leads to complete social indeterminacy: for every finite set $A$ of alternatives and every tournament $R$ on $A$, $R$ is the social preference $F_{G_k}(R_1, \dots, R_n)$ of some profile of strict linear orders on $A$, for all sufficiently large $k$. The games need not be monotone.

## Proof sketch

By McGarvey's theorem some profile of $n_0$ strict orders realizes $R$ as its strict majority relation, so each pair with $a \mathrel{R} b$ is supported by at least a fraction $1/2 + 1/(2n_0)$ of these voters. Give each voter of $G_k$ independently one of the $n_0$ orders, uniformly. For each such pair the voters preferring $a$ to $b$ form a random coalition with inclusion probability at least $1/2 + 1/(2n_0)$, which is winning with probability greater than $1 - 1/\binom{|A|}{2}$ for large $k$; a union bound over the pairs gives a positive probability that the social preference equals $R$.

## Depends on

- [Strong simple games, information aggregation and social indeterminacy](strong-simple-games-and-aggregation.md)

## Proof depends on

- [McGarvey realization](../../voting-rules-and-majority-relations/mcgarvey-realization-of-tournaments-with-ties/exists-profile-net-preference-eq-of-beat.md)

## Sources

- G. Kalai, "Social Indeterminacy", *Econometrica* 72(5) (2004), 1565–1581, <https://doi.org/10.1111/j.1468-0262.2004.00543.x>; published version, on G. Kalai's page: <https://gilkalai.wordpress.com/wp-content/uploads/2009/05/indeterminacy.pdf>. Theorem 1.5, derived from Theorem 2.1 and Corollary 2.2 (Section 2.2) with McGarvey's theorem; the remark after Corollary 2.2 notes that monotonicity is not needed.
