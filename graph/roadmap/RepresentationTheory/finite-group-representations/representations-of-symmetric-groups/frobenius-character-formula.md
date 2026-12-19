# Frobenius character formula for the Specht modules

Let $n$ be a positive integer and let $\lambda = (\lambda_1, \dots, \lambda_p)$ be a [partition](young-diagrams-and-tableaux.md) of $n$ with $p$ parts; set $\lambda_j = 0$ for $j > p$. For a sequence $\mathbf{i} = (i_1, i_2, \dots)$ of nonnegative integers with $\sum_{m \ge 1} m\, i_m = n$, let $C_{\mathbf{i}}$ be the conjugacy class of $S_n$ consisting of the permutations that have exactly $i_m$ cycles of length $m$ for every $m \ge 1$, fixed points counting as cycles of length $1$. Let $N \ge p$, let $x_1, \dots, x_N$ be variables, let $H_m(x) = \sum_{j=1}^{N} x_j^m$ be the power sums, let

$$\Delta(x) = \prod_{1 \le i < j \le N} (x_i - x_j)$$

be the Vandermonde product, and let $\rho = (N - 1, N - 2, \dots, 1, 0)$. Then the value of the [character](../characters-of-representations/representation-character.md) $\chi_{V_\lambda}$ of the [Specht module](specht-module.md) $V_\lambda$ on the class $C_{\mathbf{i}}$ is the coefficient of the monomial

$$x^{\lambda + \rho} = \prod_{j=1}^{N} x_j^{\lambda_j + N - j}$$

in the polynomial

$$\Delta(x) \prod_{m \ge 1} H_m(x)^{i_m}.$$

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Specht module $V_\lambda$](specht-module.md)
- [Character of a representation](../characters-of-representations/representation-character.md)
- [Cycle type classifies conjugacy classes of permutations](../../../NumberTheory/zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-01/exists-conj-classes-perm-equiv-partition.md)

## Proof depends on

- [Character of the permutation module $U_\lambda$](character-of-permutation-module.md)
- [Kostka numbers: decomposition of the permutation modules into Specht modules](kostka-decomposition-of-permutation-modules.md)
- [Specht modules are the irreducible representations of the symmetric group](classification-of-irreducible-representations.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.15, Theorem 5.15.1, p. 118, proved on pp. 118–120; p. 116 (the classes $C_{\mathbf{i}}$ and the power sums $H_m$).
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Theorem 4.47, p. 61.
- Y. Zhao, [*Young Tableaux and the Representations of the Symmetric Group*](https://yufeizhao.com/research/youngtab-hcmr.pdf), Harvard College Mathematics Review 2.2, §4.4, Theorem 26, p. 41 (the coefficient formula with one variable per part of the diagram).
