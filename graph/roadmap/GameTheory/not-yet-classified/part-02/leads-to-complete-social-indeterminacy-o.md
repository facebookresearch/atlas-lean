# Information aggregation implies social indeterminacy

For each $k \in \mathbb{N}$ let $G_k$
be a strong simple game on a finite set $N_k$ of voters: it assigns to every coalition
$S \subseteq N_k$ the worth $G_k(S) \in \{0, 1\}$, with $G_k(\emptyset) = 0$, $G_k(N_k) = 1$ and
$G_k(S) + G_k(N_k \setminus S) = 1$, and $S$ is winning if $G_k(S) = 1$. The games need not be
monotone. Suppose that information aggregation in $(G_k)$ is asymptotically complete: for every
$p \in (1/2, 1]$, the probability $P_p(G_k)$ that a random coalition of $N_k$, containing each
voter independently with probability $p$, is winning tends to $1$ as $k \to \infty$. Then
$(G_k)$ leads to complete social indeterminacy, that is, for every finite set $A$ of alternatives
and every tournament $R$ on $A$ (a relation such that $a R a$ holds for no $a$ and exactly one of
$a R b$ and $b R a$ holds for any two distinct $a, b \in A$), there is $k_0$ such that for every
$k \ge k_0$ some profile $(R_i)_{i \in N_k}$ of strict linear orders on $A$ has social preference
$R$: for all $a, b \in A$, $a R b$ exactly when the coalition of the voters $i$ with $a R_i b$ is
winning in $G_k$.

## Sources

- G. Kalai, "Social Indeterminacy", *Econometrica* 72(5) (2004), 1565–1581 (the version read: the published version, posted on G. Kalai's page), Theorem 1.5, p. 1568, proved in Section 2.2, pp. 1570–1571, from Theorem 2.1, Corollary 2.2 and McGarvey's theorem, with the remark there that monotonicity is not needed. The source states it for its asymmetric relations, in which exactly one of $a R b$ and $b R a$ holds for any two distinct alternatives, with an index $k(m)$ for each number $m$ of alternatives and each asymmetric relation.
