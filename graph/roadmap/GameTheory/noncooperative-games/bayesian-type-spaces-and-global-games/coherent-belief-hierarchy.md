# Coherent belief hierarchy

For a compact Hausdorff space $X$, $\Delta(X)$ denotes the set of regular Borel probability measures on $X$ with the weak-$\ast$ topology. Let $N=\lbrace 1,\dots,n\rbrace$ be a finite set of players and $\Theta$ a compact Hausdorff space of states of nature. Set $X^0_i=\Theta$ and, for $k\ge 1$,

$$
X^k_i=X^{k-1}_i\times\prod_{j\ne i}\Delta(X^{k-1}_j).
$$

A belief hierarchy of player $i$ is a sequence $(\mu^1_i,\mu^2_i,\dots)$ with $\mu^k_i\in\Delta(X^{k-1}_i)$ for every $k\ge 1$. It is coherent if, for every $k\ge 1$, the marginal of $\mu^{k+1}_i$ on $X^{k-1}_i$ equals $\mu^k_i$, where $X^k_i=X^{k-1}_i\times\prod_{j\ne i}\Delta(X^{k-1}_j)$ is projected onto its first factor. The set $H_i$ of coherent belief hierarchies of player $i$ carries the topology it inherits from the product $\prod_{k\ge 1}\Delta(X^{k-1}_i)$.

## Sources

- Jean-François Mertens and Shmuel Zamir, "Formulation of Bayesian analysis for games with incomplete information", *International Journal of Game Theory* 14(1):1–29, 1985, [doi:10.1007/bf01770224](https://doi.org/10.1007/bf01770224), Section 2, Definition 2.1 (coherent beliefs hierarchies).
