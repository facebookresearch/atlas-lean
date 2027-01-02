# Eventual upper-break spacing under a lower-break bound

Let $p$ be prime and let $K$ be a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$. Normalize $v_K$ by $v_K(K^\times)=\mathbb Z$ and put $e=v_K(p)$. Let $L/K$ be a totally ramified Galois extension with $G=\operatorname{Gal}(L/K)$ a $p$-adic Lie group of dimension $d>0$ and $(G(n))_{n\ge 1}$ a Lie filtration by open normal subgroups with $\bigcap_{n\ge1}G(n)=\{1\}$, a neighbourhood basis at the identity. For each integer $n\ge 1$, let $K_n=L^{G(n)}$ be the fixed field of $G(n)$ and $Q_n=\operatorname{Gal}(K_n/K)$. Define $v_n=\inf\{v\ge 0:Q_n^v=\{1\}\}$ and $u_n=\inf\{u\ge 0:(Q_n)_u=\{1\}\}$ using real upper and lower indices, respectively. In the lower numbering, use the group at $\lceil u\rceil$ for a real index $u$ and the valuation normalized by $v_{K_n}(K_n^\times)=\mathbb Z$. Put $e_n=v_{K_n}(p)$. Assume $u_n\le e_n/(p-1)$ for every integer $n\ge 1$. Then there are an integer $n_1\ge 1$ and a real constant $c_1$ such that for every integer $n\ge n_1$,

$$v_{n+1}-v_n=e,\qquad v_n=ne+c_1.$$

## Depends on

- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md)
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md)

## Proof depends on

- [A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra](../../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-eventually-given-by-the-exponential-of-a-lattice.md)
- [Finite quotients in exponential coordinates](deep-lie-filtration-quotients.md)
- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md)
- [Lower bound for the lower ramification break of a small abelian p-extension](lower-bound-for-small-abelian-p-extensions.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, Theory of p-adic Galois Representations, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>, §1.4.1, (1.61)–(1.64), pp. 34–35, and proof of Proposition 1.91, p. 35, with its normalized lower-break estimate taken as a hypothesis.
