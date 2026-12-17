# A shifted Lie subgroup lies in the upper ramification group

Let $p$ be prime and $K$ a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$. Normalize $v_K$ by $v_K(K^\times)=\mathbb Z$ and set $e=v_K(p)$. Let $L/K$ be a totally ramified Galois extension with $G=\operatorname{Gal}(L/K)$ a $p$-adic Lie group of dimension $d>0$. Suppose the Lie exponential gives a bijective exponential chart $\exp:\mathcal L\to G$ with inverse $\log$, where $\mathcal L$ is a full $\mathbb Z_p$-lattice in $\operatorname{Lie}(G)$ with $[\mathcal L,\mathcal L]\subseteq p^3\mathcal L$. Set $G(n)=\exp(p^n\mathcal L)$ for integers $n\ge 1$. Write $G^v$ for the upper ramification group of $L/K$ and set $v_n=\inf\{v\ge 0:(G/G(n))^v=\{1\}\}$ for the upper numbering of $L^{G(n)}/K$, where $L^{G(n)}$ is the fixed field of $G(n)$. Fix an integer $n_1\ge 2$ and a real $c_1$ such that $v_n=ne+c_1$ for all integers $n\ge n_1$. For a real $\alpha\ge 1$, put $c_0=c_1+\alpha e/(p-1)$.

For each integer $n\ge n_1$, let $M_n$ be the image of $G^{ne+c_0}G(2n)/G(2n)$ under $gG(2n)\mapsto p^{-n}\log(g)+p^n\mathcal L$, the isomorphism from $G(n)/G(2n)$ to the additive group of $\mathcal L/p^n\mathcal L$. The image is defined since $ne+c_0>v_n$. Set $M=\{x\in\mathcal L:x+p^n\mathcal L\in M_n\text{ for every integer }n\ge n_1\}$. If $M$ spans $\operatorname{Lie}(G)$ over $\mathbb Q_p$, then there is an integer $n_0\ge 0$ such that $p^{n_0}\mathcal L\subseteq M$ and, for every integer $n\ge n_1$ with $n>n_0$,

$$G(n+n_0)\subseteq G^{ne+c_0}.$$

## Depends on

- [Finite quotients in exponential coordinates](deep-lie-filtration-quotients.md)
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md)

## Proof depends on

None.

## Sources

- J.-M. Fontaine and Y. Ouyang, Theory of p-adic Galois Representations, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>, §1.4.1, proof of Theorem 1.92, p. 37, paragraph following the proof of Lemma 1.94.
