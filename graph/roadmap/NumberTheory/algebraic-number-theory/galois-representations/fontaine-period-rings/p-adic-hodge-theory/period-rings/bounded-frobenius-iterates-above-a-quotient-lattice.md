# Bounded Frobenius iterates above a quotient lattice

**Lemma (Fontaine–Ouyang, proof of Lemma 8.28 (2)).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its ring of Witt vectors, and let $D$ be a $\varphi$-module over $K_0=W[1/p]$ with slope subspaces $D^\mu$. Let $h$ be a positive integer and let $d\le d_0$ be integers with $D=D^{d/h}$. Put $U=D^{d_0/h}$ and $T=p^{-d_0}\varphi^h$. Let $M$ be a $W$-lattice in $D$ such that $p^{-d}\varphi^h(M)\subseteq M$ and $T(M\cap U)\subseteq M\cap U$. If $x\in D$ satisfies $T^n x\in M+U$ for every integer $n\ge 1$, there is an integer $N\ge 0$ such that $T^n x\in p^{-N}M$ for all $n\ge 1$.

For $n\ge 1$, let $k_n$ be the least nonnegative integer with $T^n x\in p^{-k_n}M$. Choose $x_n\in M$ with $T^n x-x_n\in U$. Then $T^n x=x_n+p^{-k_n}y_n$ for some $y_n\in M\cap U$. Since $T(M)\subseteq p^{-(d_0-d)}M$ and $T(y_n)\in M\cap U$, applying $T$ to this decomposition gives $k_{n+1}\le\max\{k_n,d_0-d\}$. Thus $N=\max\{k_1,d_0-d\}$ works.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the slope subspaces

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, the bound on $k_n$ in the proof of Lemma 8.28 (2), p. 202. <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>
