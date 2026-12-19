# Stable image of normalized Frobenius modulo p

**Lemma (Fontaine–Ouyang, proof of Proposition 8.31).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its Witt ring, and put $K_0=W[1/p]$. Let $D$ be a finite-dimensional $K_0$-vector space with a bijective map $\varphi$ semilinear for Witt Frobenius. For integers $h\geq 1$ and $d$, put $T=p^{-d}\varphi^h$. If $M$ is a $W$-lattice in $D$ with $T(M)\subseteq M$, the images

$$V_n=(T^n(M)+pM)/pM\subseteq M/pM,\qquad n\geq 0,$$

form a descending chain that stabilizes. For every $N\geq 1$ at which the chain has stabilized, the map induced by $T^N$ on $M/pM$ has image $V_N$ and restricts to a bijection of $V_N$.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the normalized Frobenius on a lattice.

## Proof

The map induced by $T$ on $M/pM$ sends $V_n$ onto $V_{n+1}$. The chain stabilizes because $M/pM$ is finite-dimensional over $k$. At a stationary term, the restriction is a surjective semilinear map over an automorphism of $k$, so it is bijective. Its $N$-fold iterate is therefore bijective on $V_N$ as well.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, proof of Proposition 8.31, pp. 203–204: <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>.
