# Rank bound for Frobenius nilpotence modulo p

**Lemma (Fontaine–Ouyang, proof of Lemma 8.29 (2)).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its ring of Witt vectors, and let $D$ be a $\varphi$-module of dimension $l\ge 1$ over $K_0=W[1/p]$, with slope subspaces $D^\mu$. Let $d$ be an integer and $h$ a positive integer. Suppose $D^\nu=D$ for some rational $\nu>d/h$. For every $W$-lattice $L$ in $D$ stable under $T=p^{-d}\varphi^h$, the induced semilinear endomorphism of $L/pL$ has zero $l$-th iterate. Equivalently, $T^l(L)\subseteq pL$.

Choose a positive integer $\alpha$ with $d/h+1/(\alpha h)\le\nu$. At this higher cutoff there is a lattice $M$ stable under $p^{-1}T^\alpha$, so $T^{n\alpha}(M)\subseteq p^nM$ for every $n\ge 0$. Comparing the lattices $M$ and $L$ gives $T^{n\alpha}(L)\subseteq pL$ for sufficiently large $n$. The successive images of the induced map on $L/pL$ therefore eventually vanish. Equality of two consecutive images would make all later images equal, so their dimensions drop strictly until they reach zero. The initial dimension is $l$, giving the claimed bound.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the decreasing filtration and the existence of a stable lattice at a cutoff where the full space occurs

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, the stable-lattice and reduction-modulo-$p$ argument in the proof of Lemma 8.29 (2), p. 203. <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>
