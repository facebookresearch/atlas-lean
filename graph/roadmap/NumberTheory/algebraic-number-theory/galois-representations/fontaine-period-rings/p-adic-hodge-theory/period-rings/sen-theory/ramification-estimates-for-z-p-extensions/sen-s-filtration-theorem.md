# Sen's filtration theorem

This node is still to be broken down. It covers Sen's theorem that the upper numbering and the Lie filtration of a totally ramified $p$-adic Lie extension agree. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $e = v_K(p)$, and $L/K$ a totally ramified Galois extension whose group $G$ is a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$ with $\bigcap_{n\ge1}G(n)=\{1\}$ (a neighbourhood basis at the identity), as on [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md). With the ramification groups $G^v$ in the upper numbering of [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), there is a constant $c$ such that

$$G^{ne+c} \subseteq G(n) \subseteq G^{ne-c} \qquad (1.66)$$

for all $n$. For $G \cong \mathbb{Z}_p$ the estimate on the breaks behind it is [Upper ramification breaks of a totally ramified Z_p-extension](upper-breaks-of-a-totally-ramified-z-p-extension.md).

## Depends on

- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for the groups $G^v$
- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md), for Lie filtrations

## Proof depends on


- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md), for (1.63)
- [p-th powers of the upper ramification groups of a finite abelian p-extension](p-th-powers-of-upper-ramification-groups.md), for (1.67), $(G^{ne+c_0})^p G(2n+1) = G^{(n+1)e+c_0} G(2n+1)$, from (1.59) applied to $G(n)/G(2n+1)$
- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md) and [Lower bound for the lower ramification break of a small abelian p-extension](lower-bound-for-small-abelian-p-extensions.md), in the proof of Proposition 1.91
- the $p$-adic Lie theory and the steps listed under Expansion
- [A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra](../../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-eventually-given-by-the-exponential-of-a-lattice.md)
- [Finite quotients in exponential coordinates](deep-lie-filtration-quotients.md)
- [Eventual upper-break spacing under a lower-break bound](eventual-upper-break-spacing.md)
- [Triviality of Sen's saturated ramification quotient](sen-ramification-quotient-trivial.md)
- [A shifted Lie subgroup lies in the upper ramification group](sen-closed-ramification-inclusion.md)

## Expansion

Justify the uniform estimate $u_n/e_n\le 1/(p-1)$ used in the proof of Proposition 1.91 (§1.4.1, p. 35) to obtain unconditional eventual upper-break spacing. For each integer $n\ge 1$, let $K_n=L^{G(n)}$, let $e_n=v_{K_n}(p)$ with $v_{K_n}(K_n^\times)=\mathbb Z$, and let $u_n$ be the infimum of the real indices $u\ge 0$ at which the lower ramification group of $\operatorname{Gal}(K_n/K)$ is trivial. For the [quotient argument](sen-ramification-quotient-trivial.md), prove the same lower-break estimate for every closed normal subgroup $H$ of $G$ with $\dim(G/H)>0$ and every integer $n\ge1$: the largest lower break of $L^{G(n)H}/K$ must be at most $v_{L^{G(n)H}}(p)/(p-1)$, with the valuation normalized on the top field. This includes $H=\{1\}$ and, when the quotient has positive dimension, the saturated subgroup $N$ of Lemma 1.94. The closedness step takes the resulting full-rank module as its premise.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 32 (Fontaine–Ouyang attribute this approach to S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, in their §1.4.1, p. 32); the Lie filtration, p. 34; Proposition 1.91 with its proof and (1.65), and Theorem 1.92 ((1.66)), p. 35; Remark 1.93, the proof of Theorem 1.92 with (1.67) and Lemma 1.94, pp. 36–37.
