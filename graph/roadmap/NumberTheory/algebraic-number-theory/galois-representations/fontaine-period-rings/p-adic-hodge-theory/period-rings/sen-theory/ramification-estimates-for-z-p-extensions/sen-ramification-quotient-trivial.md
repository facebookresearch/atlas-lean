# Triviality of Sen's saturated ramification quotient

Let $p$ be prime and $K$ a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$. Normalize $v_K$ by $v_K(K^\times)=\mathbb Z$ and set $e=v_K(p)$. Let $L/K$ be a totally ramified Galois extension with $G=\operatorname{Gal}(L/K)$ a $p$-adic Lie group of dimension $d>0$. Suppose the Lie exponential gives a bijective exponential chart $\exp:\mathcal L\to G$ with inverse $\log$, where $\mathcal L$ is a full $\mathbb Z_p$-lattice in $\operatorname{Lie}(G)$ with $[\mathcal L,\mathcal L]\subseteq p^3\mathcal L$. Set $G(n)=\exp(p^n\mathcal L)$ for integers $n\ge 1$. Write $G^v$ for the upper ramification group of $L/K$ and set $v_n=\inf\{v\ge 0:(G/G(n))^v=\{1\}\}$ for the upper numbering of $L^{G(n)}/K$, where $L^{G(n)}$ is the fixed field of $G(n)$. Fix an integer $n_1\ge 2$ and a real $c_1$ such that $v_n=ne+c_1$ for all integers $n\ge n_1$. For a real $\alpha\ge 1$, put $c_0=c_1+\alpha e/(p-1)$.

Assume the following lower-break bound for quotients: for every closed normal subgroup $H$ with $\dim(G/H)>0$ and every integer $n\ge 1$, the largest lower break of $L^{G(n)H}/K$ is at most $v_{L^{G(n)H}}(p)/(p-1)$. Here the largest lower break is the infimum of the real indices $u\ge 0$ at which the lower group is trivial, using the group at $\lceil u\rceil$ and the valuation on the top field normalized to have value group $\mathbb Z$.

For each integer $n\ge n_1$, one has $G^{ne+c_0}\subseteq G(n)$ since $ne+c_0>v_n$. Let $M_n$ be the image of $G^{ne+c_0}G(2n)/G(2n)$ under the group isomorphism $gG(2n)\mapsto p^{-n}\log(g)+p^n\mathcal L$ into $\mathcal L/p^n\mathcal L$. Define

$$M=\{x\in\mathcal L:x+p^n\mathcal L\in M_n\text{ for every integer }n\ge n_1\},\qquad I=\operatorname{span}_{\mathbb Q_p}(M)\cap\mathcal L.$$

Then $I=\mathcal L$; equivalently, for $N=\exp(I)$, the quotient $G/N$ is trivial.

## Depends on

- [Finite quotients in exponential coordinates](deep-lie-filtration-quotients.md)
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md)

## Proof depends on

- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md)
- [p-th powers of the upper ramification groups of a finite abelian p-extension](p-th-powers-of-upper-ramification-groups.md)
- [Eventual upper-break spacing under a lower-break bound](eventual-upper-break-spacing.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, Theory of p-adic Galois Representations, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>, §1.4.1, proof of Theorem 1.92, (1.67) and the construction preceding Lemma 1.94, p. 36; Lemma 1.94 and its proof, pp. 36–37.
