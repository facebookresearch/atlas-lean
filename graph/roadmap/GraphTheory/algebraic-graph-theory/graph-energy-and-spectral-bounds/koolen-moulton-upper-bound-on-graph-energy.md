# Koolen–Moulton upper bound on graph energy

If a graph has $n$ vertices and $m\ge n/2$ edges, its energy is at most $2m/n+\sqrt{(n-1)(2m-(2m/n)^2)}$, with equality only for perfect matchings, complete graphs and suitable strongly regular graphs; hence $E(G)\le\tfrac n2(1+\sqrt n)$.

Let $G$ be a finite simple graph with $n\ge1$ vertices, $m$ edges and adjacency eigenvalues $\lambda_1\ge\dots\ge\lambda_n$, and let $E(G)=\sum_i|\lambda_i|$. If $2m\ge n$, then

$$E(G)\le\frac{2m}{n}+\sqrt{(n-1)\Big(2m-\Big(\frac{2m}{n}\Big)^2\Big)},$$

where the radicand is nonnegative because $2m/n\le n-1$. Equality holds iff $G\cong\tfrac n2K_2$, or $G\cong K_n$, or $G$ is a connected non-complete strongly regular graph whose two eigenvalues other than its degree $2m/n$ both have absolute value $\sqrt{(2m-(2m/n)^2)/(n-1)}$. Consequently every graph on $n$ vertices satisfies

$$E(G)\le\frac n2\big(1+\sqrt n\big),$$

with equality iff $G\cong K_4$ ($n=4$), or $G$ is a non-complete strongly regular graph with parameters $\big(n,\tfrac{n+\sqrt n}2,\tfrac{n+2\sqrt n}4,\tfrac{n+2\sqrt n}4\big)$, which requires $n\ge16$ ($n=s^2$ with $s$ even and $s\ge4$). The hypothesis $2m\ge n$ is used to compare $\lambda_1$ with the average degree; for $2m<n$ McClelland's bound $E(G)\le\sqrt{2mn}<n$ applies, which also gives the second bound in that range.

## Context

Research-level spectral graph theory. Koolen and Moulton sharpened McClelland's bound by separating the largest eigenvalue, which is at least the average degree; the resulting maximal-energy graphs are strongly regular, linking extremal $\pi$-electron energy to algebraic combinatorics.

## Depends on

- [Graph energy](graph-energy.md)

## Proof depends on

- [McClelland's upper bound on graph and π-electron energy](mcclelland-upper-bound-on-graph-energy.md)
- [Non-principal eigenvalues of a connected non-complete strongly regular graph](../strongly-regular-graphs-and-classical-families/strongly-regular-graphs/srg-nonprincipal-eigenvalue-quadratic.md)

## Proof sketch

By Cauchy–Schwarz on $\lambda_2,\dots,\lambda_n$ and $\sum_i\lambda_i^2=2m$, $E(G)\le\lambda_1+\sqrt{(n-1)(2m-\lambda_1^2)}=:f(\lambda_1)$. The function $f$ is decreasing on $[\sqrt{2m/n},\sqrt{2m}]$, and the Rayleigh quotient with $\mathbf 1$ gives $\lambda_1\ge2m/n$, which lies in that interval exactly when $m=0$ or $2m\ge n$; hence $E(G)\le f(2m/n)$. The equality classification is for $2m\ge n$. There equality forces $\lambda_1=2m/n$ (so $G$ is regular) and $|\lambda_2|=\dots=|\lambda_n|$. A regular graph with these properties is $K_n$ (one nontrivial eigenvalue $-1$), $\tfrac n2K_2$ (disconnected: then all $|\lambda_i|$ equal the degree, which forces degree $1$), or connected with exactly three distinct eigenvalues, i.e. strongly regular. Maximizing $f(2m/n)$ over $m$ gives the second bound, attained iff $2m/n=(n+\sqrt n)/2$ and the first bound is an equality; with that degree, $K_n$ qualifies only for $n=4$, the perfect matching never does, and integrality of the strongly regular parameters forces $n=s^2$ with $s$ even, so the non-complete case has $n\ge16$.

## Sources

- Jack H. Koolen and Vincent Moulton, *Maximal Energy Graphs*, Advances in Applied Mathematics 26(1) (2001) 47–52. <https://doi.org/10.1006/aama.2000.0705>
