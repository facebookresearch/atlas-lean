# Fixed-vector injectivity for normalized Frobenius

**Lemma (after Fontaine–Ouyang, Lemma 3.21 and Corollary 8.26(1)).** Let $k$ be algebraically closed of characteristic $p$, let $W=W(k)$ be its Witt ring, and let $K_0=W[1/p]$ with Witt Frobenius $\sigma$. Let $D$ be a finite-dimensional $K_0$-vector space with a bijective $\sigma$-semilinear map $\varphi$. Suppose $d$ and $h$ are integers with $h\ge 1$ and there is a $W$-lattice $M$ in $D$ such that $p^{-d}\varphi^h(M)=M$. Let $F$ be the fixed field of $\sigma^h$ in $K_0$ and let $V=\{v\in D : \varphi^h(v)=p^d v\}$. Then the multiplication map

$$K_0\otimes_F V \longrightarrow D,\qquad a\otimes v\longmapsto av$$

is injective.

**Proof.** The operator $T=p^{-d}\varphi^h$ is $\sigma^h$-semilinear and fixes $V$, so $V$ is an $F$-vector space. Suppose a finite $F$-linearly independent family in $V$ were dependent over $K_0$. Choose a minimal dependent subfamily $v_1,\ldots,v_m$ and normalize its relation to write $v_m=\sum_{i=1}^{m-1}a_i v_i$ with $a_i\in K_0$. Applying $T$ gives the same expression with coefficients $\sigma^h(a_i)$. The vectors $v_1,\ldots,v_{m-1}$ are independent over $K_0$ by minimality, so $\sigma^h(a_i)=a_i$ for each $i$. The relation is therefore over $F$, a contradiction. Thus an $F$-basis of $V$ stays independent over $K_0$, which proves injectivity.

## Depends on

- [Weakly admissible filtered (φ, N)-modules](../weakly-admissible-filtered-phi-n-modules.md), for $\varphi$-modules over $K_0$ (the case $N=0$).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §3.2.3, Lemma 3.21, p. 75, for the normalized-relation proof of fixed-vector independence; §8.2.2, Definition 8.23, p. 200, and Corollary 8.26(1), p. 201, for the slope hypothesis and the fixed-vector comparison to which the argument is applied.
