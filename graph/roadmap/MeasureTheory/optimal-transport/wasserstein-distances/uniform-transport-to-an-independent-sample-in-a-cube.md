# Uniform transport to an independent sample in a cube

Let $m\ge2$, $Q=(0,1)^m$, $\lambda\ge1$ and $\beta>1$, and put $q_2=3/4$ and $q_m=1/m$ for $m\ge3$. There are constants $B$ and $C$ that depend only on $m,\lambda$ and $\beta$ such that the following holds. Let $\nu$ be a probability measure on $Q$ with a density with values in $[\lambda^{-1},\lambda]$, let $n\ge2$, let $X_1,\dots,X_n$ be independent with law $\nu$, and let $\nu_n=\frac1n\sum_{l=1}^n\delta_{X_l}$. With probability at least $1-Cn^{-\beta}$ there is a [coupling](../monge-kantorovich-existence-theorem/couplings.md) $\pi$ of $\nu$ and $\nu_n$ with

$$
|x-y|\le B\,n^{-1/m}(\log n)^{q_m}\qquad\text{for }\pi\text{-almost every }(x,y).
$$

## Depends on

- [Couplings](../monge-kantorovich-existence-theorem/couplings.md)

## Proof depends on

- [Uniform transport between nearby densities on a cube](uniform-transport-between-nearby-densities-on-a-cube.md)

## Expansion

Compare the statement with the theorem of García Trillos and Slepčev cited below, which is for bounded connected open sets with Lipschitz boundary. Then separate the case $m\ge3$, by dyadic subcubes with the counts of the sample points and the transport between nearby densities, from the case $m=2$, which rests on the matching bound of Leighton and Shor.

## Sources

- N. García Trillos and D. Slepčev, *On the rate of convergence of empirical measures in ∞-transportation distance*, Canadian Journal of Mathematics 67 (2015), no. 6, 1358–1383, Theorem 1.1 (not read; unverified).
- T. Leighton and P. Shor, *Tight bounds for minimax grid matching with applications to the average case analysis of algorithms*, Combinatorica 9 (1989), 161–187 (not read; unverified), for the uniform density and $m=2$.
- P. W. Shor and J. E. Yukich, *Minimax grid matching and empirical measures*, Annals of Probability 19 (1991), 1338–1348 (not read; unverified), for the uniform density and $m\ge3$.
