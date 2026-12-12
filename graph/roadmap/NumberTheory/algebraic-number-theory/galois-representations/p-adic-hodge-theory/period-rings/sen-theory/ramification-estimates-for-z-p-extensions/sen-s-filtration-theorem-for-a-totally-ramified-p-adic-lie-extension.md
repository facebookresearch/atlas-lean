# Sen's filtration theorem for a totally ramified p-adic Lie extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $e = v_K(p)$, and $L/K$ a totally ramified Galois extension whose group $G = \operatorname{Gal}(L/K)$ is a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-of-a-p-adic-lie-group.md). With the ramification groups $G^v$ ($v \ge -1$) in the upper numbering of [Upper numbering of an infinite Galois extension of a local field](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), there is a constant $c$ such that

$$G^{ne+c} \subseteq G(n) \subseteq G^{ne-c} \qquad (1.66)$$

for all $n \ge 1$, the right-hand inclusion for those $n$ with $ne - c \ge -1$, where $G^{ne-c}$ is defined. So the filtration of $G$ by the upper ramification groups agrees with its Lie filtration.

## Depends on

- [Lie filtration of a p-adic Lie group](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for the groups $G^v$

## Proof depends on

- [A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-eventually-given-by-the-exponential-of-a-lattice.md), to assume (1.65) after replacing $G$ by some $G(n_0)$, and for $\exp \circ p^n$ carrying $p^{n_0}\mathcal{L}/p^n\mathcal{L}$ onto $G(n + n_0)/G(2n)$
- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md), for (1.62)–(1.63), which pass (1.66) between $G$ and $G(n_0)$ and give $G^v \subseteq G(n)$ for $v > v_n$
- [Upper ramification breaks of a totally ramified p-adic Lie extension](upper-breaks-of-a-totally-ramified-p-adic-lie-extension.md), for $v_n = ne + c_1$ for large $n$, hence $G^{ne+c_0} \subseteq G(n)$, the left-hand inclusion
- [The logarithms of the upper ramification groups span the Lie algebra](logarithms-of-upper-ramification-groups-span-the-lie-algebra.md), for $p^{n_0}\mathcal{L} \subseteq M$, so that $p^{n_0}\mathcal{L}/p^n\mathcal{L} \subseteq M_n$ and $G(n + n_0)/G(2n) \subseteq G^{ne+c_0}G(2n)/G(2n)$ for large $n$
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for $G^{ne+c_0} = \varprojlim_m G^{ne+c_0}G(m)/G(m)$ being closed, which gives $G(n + n_0) \subseteq G^{ne+c_0}$, the right-hand inclusion

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 32 ("we shall give the proof of Sen's theorem that the Lie filtration and the ramification filtration agree in a totally ramified $p$-adic Lie extension. We follow the beautiful paper of Sen [Sen72]"); Theorem 1.92, p. 35 ("There is a constant $c$ such that $G^{ne+c} \subset G(n) \subset G^{ne-c}$ for all $n$"); Remark 1.93 ("The above theorem means that the filtration of $G$ by upper numbering ramification subgroups agrees with the Lie filtration") and the proof of Theorem 1.92, p. 36, ending p. 37 ("Applying the operation $\exp \circ p^n$, we get $G(n + n_0)/G(2n) \subset G^{ne+c_0}G(2n)/G(2n)$. Thus $G^{ne+c_0}$ contains elements of $G(n + n_0)$ which generate $G(n + n_0)$ modulo $G(n + n_0 + 1)$. It follows that $G^{ne+c_0} \supset G(n + n_0)$ as $G^{ne+c_0} = \varprojlim_m G^{ne+c_0}G(m)/G(m)$ is closed. This completes the proof of the theorem."). The theorem is S. Sen's, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, as cited by Fontaine–Ouyang (§1.4.1, p. 32; bibliography, [Sen72]).
