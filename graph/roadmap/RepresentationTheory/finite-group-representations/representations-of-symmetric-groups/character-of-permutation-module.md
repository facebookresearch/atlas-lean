# Character of the permutation module $U_\lambda$

Let $n$ be a positive integer and let $\lambda = (\lambda_1, \dots, \lambda_p)$ be a [partition](young-diagrams-and-tableaux.md) of $n$ with $p$ parts; set $\lambda_j = 0$ for $j > p$. For a sequence $\mathbf{i} = (i_1, i_2, \dots)$ of nonnegative integers with $\sum_{m \ge 1} m\, i_m = n$, let $C_{\mathbf{i}}$ be the conjugacy class of $S_n$ consisting of the permutations that have exactly $i_m$ cycles of length $m$ for every $m \ge 1$, fixed points counting as cycles of length $1$ (see [cycle type classifies conjugacy classes of permutations](../../../NumberTheory/zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-01/exists-conj-classes-perm-equiv-partition.md)). Let $N \ge p$, let $x_1, \dots, x_N$ be variables, and let

$$H_m(x) = \sum_{j=1}^{N} x_j^m \qquad (m \ge 1)$$

be the power sum polynomials. Then the value of the [character](../characters-of-representations/representation-character.md) $\chi_{U_\lambda}$ of the [permutation module](permutation-module.md) $U_\lambda = \operatorname{Ind}_{P_\lambda}^{S_n} \mathbb{C}$ on the class $C_{\mathbf{i}}$ is the coefficient of the monomial $x^\lambda = \prod_{j=1}^{N} x_j^{\lambda_j}$ in the polynomial

$$\prod_{m \ge 1} H_m(x)^{i_m}.$$

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Permutation module $U_\lambda$](permutation-module.md)
- [Character of a representation](../characters-of-representations/representation-character.md)
- [Cycle type classifies conjugacy classes of permutations](../../../NumberTheory/zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-01/exists-conj-classes-perm-equiv-partition.md)

## Proof depends on

- [Character of an induced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.14, Theorem 5.14.3 and footnote, p. 117; p. 116 (the classes $C_{\mathbf{i}}$ and the power sums $H_m$).
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Theorem 4.46, p. 60.
- Y. Zhao, [*Young Tableaux and the Representations of the Symmetric Group*](https://yufeizhao.com/research/youngtab-hcmr.pdf), Harvard College Mathematics Review 2.2, §4.3, Proposition 11, p. 37 (the coefficient formula with one variable per part of the diagram).
