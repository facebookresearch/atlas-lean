# Convergent finite-oracle computations determine tuple orbits

Let $\mathcal A$ be a computable structure on $\mathbb N$ in a computable first-order language. Fix an effective listing $(\theta_i)_{i\in\mathbb N}$ of atomic formulas such that $\theta_i$ uses only variables among $x_0,\ldots,x_i$. The atomic diagram $D(\mathcal B)$ of a copy on $\mathbb N$ gives the truth bits of these formulas under $x_j=j$. For a tuple $\bar q=(q_0,\ldots,q_{m-1})$ in $\mathcal A$, let $D_{\mathcal A}(\bar q)$ be the first $m$ truth bits under $x_j=q_j$ for $j<m$. A computation with this finite oracle counts as convergent only if it halts without querying a bit outside the string. Suppose a single oracle program $\Gamma$ computes an isomorphism $\mathcal B\to\mathcal A$ from $D(\mathcal B)$ for every computable copy $\mathcal B$ on $\mathbb N$. Let $\bar q$ and $\bar r$ be tuples of length $m$, each with distinct entries, and let $0\le k\le m$. If $D_{\mathcal A}(\bar q)=D_{\mathcal A}(\bar r)$ and $\Gamma$ converges with that finite oracle on every input $j<k$, then some automorphism of $\mathcal A$ sends $q_j$ to $r_j$ for every $j<k$.

## Depends on

- [Computably categorical structures](computably-categorical-structure.md)

## Proof depends on

None.

## Sources

- A. Montalbán, Computable Structure Theory: Within the Arithmetic, Perspectives in Logic, Cambridge University Press (2021), doi:10.1017/9781108525749; Part 1 draft compiled June 25, 2019, proof of Theorem III.18 (Ventsov), finite-computation observation, pp. 41–42.
