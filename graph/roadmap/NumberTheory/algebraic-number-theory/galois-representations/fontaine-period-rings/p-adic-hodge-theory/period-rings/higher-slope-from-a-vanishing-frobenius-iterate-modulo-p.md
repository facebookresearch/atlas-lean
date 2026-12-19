# Higher slope from a vanishing Frobenius iterate modulo p

**Lemma (Fontaine–Ouyang, proof of Proposition 8.31).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its Witt ring, and put $K_0=W[1/p]$. Let $D$ be a finite-dimensional $\varphi$-module over $K_0$ with bijective Witt-Frobenius-semilinear operator $\varphi$. For integers $h\geq 1$ and $d$, put $T=p^{-d}\varphi^h$. Suppose $M$ is a $W$-lattice in $D$ with $T(M)\subseteq M$. If $T^N(M)\subseteq pM$ for some integer $N\geq 1$, then the slope-filtration subspace $D^{(Nd+1)/(Nh)}$ is all of $D$.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the definition of the slope-filtration subspaces.

## Proof

The inclusion says that $p^{-1}T^N=p^{-(Nd+1)}\varphi^{Nh}$ carries $M$ into itself. Thus every forward iterate of this operator takes $M$ into $M$. By the construction of the slope-filtration subspace at $(Nd+1)/(Nh)$, it contains $M$ and hence its $K_0$-span $D$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, construction of the slope subspaces before Proposition 8.27, p. 201, and proof of Proposition 8.31, p. 204: <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>.
