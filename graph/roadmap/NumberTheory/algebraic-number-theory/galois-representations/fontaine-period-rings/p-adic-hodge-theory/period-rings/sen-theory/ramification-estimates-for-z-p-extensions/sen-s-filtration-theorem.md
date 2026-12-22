# Sen's filtration theorem

This node is still to be broken down. It covers Sen's theorem that the upper numbering and the Lie filtration of a totally ramified $p$-adic Lie extension agree. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $e = v_K(p)$, and $L/K$ a totally ramified Galois extension whose group $G$ is a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md). With the ramification groups $G^v$ in the upper numbering of [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), there is a constant $c$ such that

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

## Expansion

A good expansion states and links:

1. the Lie-theoretic normalization of the proofs of Proposition 1.91 and Theorem 1.92: after replacing $G$ by some $G(n_0)$, $G = \exp \mathcal{L}$ for an order $\mathcal{L}$ of $\operatorname{Lie}(G)$ with $[\mathcal{L}, \mathcal{L}] \subseteq p^3\mathcal{L}$ and $G(n) = \exp p^n\mathcal{L}$, so that $(G : G(n)) = p^{nd}$ and $G(n)/G(n+r) \cong \mathcal{L}/p^r\mathcal{L} \cong (\mathbb{Z}/p^r\mathbb{Z})^d$ for $r \le n+1$ (1.65);
2. Proposition 1.91 in dimension $d$: there are $n_1$ and $c$ with $v_{n+1} = v_n + e$ and $v_n = ne + c$ for $n \ge n_1$, with the bound $u_n/e_n \le 1/(p-1)$ its proof uses;
3. Lemma 1.94: with $M_n = p^{-n}\log(G^{ne+c_0}G(2n)/G(2n)) \subseteq \mathcal{L}/p^n\mathcal{L}$, $M = \varprojlim M_n$, $I = \mathbb{Q}_pM \cap \mathcal{L}$ (an ideal, as the $G^v$ are normal) and $N = \exp I$, the quotient $G/N$ is trivial;
4. the conclusion: $p^{n_0}\mathcal{L} \subseteq M$, hence $G(n + n_0) \subseteq G^{ne+c_0}$, using that $G^{ne+c_0}$ is closed.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 32 (Fontaine–Ouyang attribute this approach to S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, in their §1.4.1, p. 32); the Lie filtration, p. 34; Proposition 1.91 with its proof and (1.65), and Theorem 1.92 ((1.66)), p. 35; Remark 1.93, the proof of Theorem 1.92 with (1.67) and Lemma 1.94, pp. 36–37.
