# Finite quotients in exponential coordinates

Let $p$ be prime and let $G$ be a $p$-adic Lie group of dimension $d>0$. Let $\mathcal L$ be a full $\mathbb Z_p$-lattice in $\operatorname{Lie}(G)$, meaning a free rank-$d$ $\mathbb Z_p$-submodule spanning $\operatorname{Lie}(G)$ over $\mathbb Q_p$. Suppose $[\mathcal L,\mathcal L]\subseteq p^3\mathcal L$ and the Lie exponential gives a bijective chart $\exp:\mathcal L\to G$ with inverse $\log$. In such a chart, multiplication is given by the convergent Baker–Campbell–Hausdorff series, the formal logarithm of the product of the two formal exponentials.

For every integer $n\ge 1$, set $G(n)=\exp(p^n\mathcal L)$. These open normal subgroups form a neighborhood basis at the identity and a Lie filtration: $G(1)$ is a nontrivial pro-$p$ group and $G(n)=\{g\in G:g^p\in G(n+1)\}$. Their indices are $[G:G(n)]=p^{nd}$. For integers $n\ge 1$ and $1\le r\le n+1$, the map

$$gG(n+r)\longmapsto p^{-n}\log(g)+p^r\mathcal L\qquad(g\in G(n))$$

is a group isomorphism from $G(n)/G(n+r)$ to the additive group of $\mathcal L/p^r\mathcal L$, which is isomorphic to $(\mathbb Z/p^r\mathbb Z)^d$.

## Depends on

- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md)

## Proof depends on

None.

## Sources

- J.-M. Fontaine and Y. Ouyang, Theory of p-adic Galois Representations, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>, §1.4.1, Lie filtration, p. 34, and first paragraph of the proof of Proposition 1.91, p. 35, (1.65).
