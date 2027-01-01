# Mal’cev coordinates give a lower bound on word length

Fix a finitely generated nilpotent group $G$ of class $c$ and a lower central Mal’cev basis $A=(a_{ij})$, with $1\le i\le c$ and $1\le j\le m_i$. Here $i$ indexes the quotient $\gamma_i/\gamma_{i+1}$, starting at $\gamma_1=G$, and $m_i$ is the number of basis elements in that layer.

There is a constant $K>0$ for this fixed group and basis such that the following holds. For every word $w$ in the letters of $A$ and their inverses, let $L$ be the number of letters and $u_{ij}$ the exponents in the Mal’cev normal form of the element represented by $w$. Then

$$
|u_{ij}|\le K L^i \qquad (1\le i\le c,\ 1\le j\le m_i).
$$

This includes shortest words and the empty word. Exponents for factors of finite order are the nonnegative residues prescribed by the normal form. For $c=0$ there are no indices to bound.

## Depends on

- [A Mal’cev basis adapted to the lower central series](lower-central-malcev-basis.md)
- [Mal’cev normal form with finite cyclic factors](malcev-normal-form.md)
- [Evaluating a word by multiplication](../../words-in-a-generating-set/word-products/evaluation.md)
- [Word distance of a finite subset](../../actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Commutators add lower central weights](../../../../GroupTheory/commutators-and-engel-conditions/basic-commutators/identities-and-central-series/lower-central-series-adds-weights.md)
- [Order divides the exponent of a power equal to the identity](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Sources

- J. Macdonald, A. Myasnikov, A. Nikolaev and S. Vassileva, [*Logspace and compressed-word computations in nilpotent groups*](https://arxiv.org/pdf/1503.03888v3), arXiv:1503.03888v3 (2021), §2.1, pp. 7–8, and §2.2, Theorem 2.3, inequality (5) and proof using (6)–(9), pp. 10–12. The [arXiv listing](https://arxiv.org/abs/1503.03888v3) reports acceptance in *Transactions of the AMS* (read 19 December 2026).
