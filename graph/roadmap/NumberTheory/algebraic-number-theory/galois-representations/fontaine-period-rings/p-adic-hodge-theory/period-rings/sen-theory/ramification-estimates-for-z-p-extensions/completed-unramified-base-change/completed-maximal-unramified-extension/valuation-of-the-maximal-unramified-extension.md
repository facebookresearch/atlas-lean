# The valuation of the maximal unramified extension

Let $K$ be a field complete for a discrete valuation $v_K$, with valuation ring $\mathcal{O}_K$ and uniformizer $\pi$, $K^s$ a separable closure of $K$, and $K^{\mathrm{ur}}$ the maximal unramified subextension of $K^s/K$ relative to $\mathcal{O}_K$, the union of the finite unramified extensions of $K$ in $K^s$. Then $v_K$ extends uniquely to a valuation of $K^{\mathrm{ur}}$, and its value group is that of $v_K$. So $K^{\mathrm{ur}}$ is discretely valued and $\pi$ is a uniformizer of $K^{\mathrm{ur}}$.

## Expansion

Statement prerequisites:

- [Maximal unramified subextension](../../../../../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md), for $K^{\mathrm{ur}}$

Proof prerequisites:

- [Finite unramified intermediate fields](../../../../../../../../discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), for the ramification index $1$ of a finite unramified extension

Each element of $K^{\mathrm{ur}}$ lies in a finite unramified extension $L$ of $K$ in $K^s$. As $K$ is complete, $v_K$ extends uniquely to $L$, and $L$ is complete for the extension (Milne, Theorem 7.38). The extensions to two such fields agree on their intersection, by this uniqueness, so they glue to a valuation of $K^{\mathrm{ur}}$, and it is the only one extending $v_K$. As $L/K$ is unramified, its ramification index is $1$: the maximal ideal of $\mathcal{O}_K$ generates that of $\mathcal{O}_L$, so $\pi$ is a uniformizer of $L$ and the value group of $L$ is that of $K$. Hence the value group of $K^{\mathrm{ur}}$, the union of those of the fields $L$, is that of $K$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.2, p. 24 ($K^{\mathrm{ur}}$ as the union of the finite unramified Galois extensions of $K$ in $K^s$; "The valuation of $K$ extends uniquely to $K^s$").
- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Theorem 7.38, p. 123 (for $K$ complete for a discrete absolute value, it extends uniquely to a discrete absolute value of a finite separable extension, which is complete), and footnote 10, p. 127 (unramified meaning ramification index $1$ and separable residue field extension).
