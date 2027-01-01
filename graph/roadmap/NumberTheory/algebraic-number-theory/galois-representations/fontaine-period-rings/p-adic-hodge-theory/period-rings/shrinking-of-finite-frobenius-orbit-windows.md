# Shrinking of finite Frobenius orbit windows

**Lemma (Fontaine–Ouyang, proof of Lemma 8.29 (1)).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its ring of Witt vectors, and let $D$ be a $\varphi$-module over $K_0=W[1/p]$ with slope subspaces $D^\mu$. Let $d$ be an integer and $h$ a positive integer, and suppose $D^{d/h}=0$. For every $W$-lattice $M$ in $D$, there is a positive integer $b$ such that, for every positive integer $N$,

$$
\bigcap_{i=0}^{Nb}(p^{-d}\varphi^h)^{-i}(M)\subseteq p^{2N}M.
$$

Put $T=p^{-d}\varphi^h$ and $A_j=\bigcap_{i=0}^{j}T^{-i}(M)$ for $j\ge 0$. The vanishing of $D^{d/h}$ makes the infinite intersection zero; the proof of Lemma 8.29 (1) takes a finite window $A_b\subseteq p^2M$. For $x\in A_{(N+1)b}$ and $0\le i\le Nb$, one has $T^ix\in A_b$, so $T^ix\in p^2M$. As $T$ commutes with multiplication by $p$, this puts $x$ in $p^2A_{Nb}$ and gives the bound by induction.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the description of $D^{d/h}$ by the infinite lattice intersection

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, the finite-intersection estimate in the proof of Lemma 8.29 (1), p. 202. <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>
