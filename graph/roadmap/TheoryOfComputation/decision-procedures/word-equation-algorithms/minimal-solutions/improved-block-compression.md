# Improved block compression

Improved block compression is the form of block compression in recompression that keeps the lengths of the first and last blocks of the variables' values as unknowns: it writes a system of linear Diophantine equations and inequalities declaring which maximal blocks have equal lengths, rejects unless the system has a natural solution, and replaces the blocks declared equal by one fresh letter.

Let $U = V$ be a word equation over letters $\Gamma$ and variables $\mathcal{X}$, with solutions as for [length-minimal solutions](length-minimal-solution.md); explicit letters, maximal blocks and fresh letters are as in the [recompression algorithm](../recompression/recompression.md).

- A prefix–suffix structure gives each variable $X$ occurring in $UV$ two letters $a_X, b_X \in \Gamma$ and says whether $X$ is a block variable. It has an unknown $x_X$ for each such $X$, and an unknown $y_X$ for each such $X$ that is not a block variable. A nonerasing solution $\sigma$ is coherent with it when every such $\sigma(X)$ begins with $a_X$ and ends with $b_X$, and $\sigma(X) \in a_X^+$ exactly when $X$ is a block variable.
- Replace every occurrence of a block variable $X$ by $a_X^{x_X}$, and every occurrence of any other variable $X$ by $a_X^{x_X}\, X\, b_X^{y_X}$, reading $a^x$ as a block of the letter $a$ of unknown positive length $x$. Grouping consecutive letters and such blocks of one letter, the parts of both sides between variables split into maximal blocks $E_1, \dots, E_k$, the parametrised blocks. Each $E_i$ consists of one letter, and its length is a linear expression $e_i$ in the unknowns with natural coefficients and a natural constant term.
- A partition of $\{E_1, \dots, E_k\}$ into parts, each made of blocks of one letter, gives the system $D$: for each part $\{E_{i_1}, \dots, E_{i_p}\}$ with $i_1 < \dots < i_p$ the equations $e_{i_1} = e_{i_2}, \dots, e_{i_{p-1}} = e_{i_p}$, and, for every unknown $z$, the inequality $z \ge 1$.
- For a nonerasing solution $\sigma$ coherent with the structure, let $\ell_X$ be the length of the maximal $a_X$-prefix of $\sigma(X)$ and, when $X$ is not a block variable, $r_X$ the length of its maximal $b_X$-suffix. The $\sigma$-coherent system $D_\sigma$ is the system $D$ of the partition that puts $E_i$ and $E_j$ in one part exactly when they consist of the same letter and $e_i$ and $e_j$ take the same value at $x_X = \ell_X$, $y_X = r_X$.

Improved block compression applied to $U = V$ guesses a prefix–suffix structure and a partition, builds $D$, and rejects unless $D$ has a solution in natural numbers. It then replaces the occurrences of the variables as above, deletes from both sides some variables $X$ that are not block variables and have $a_X \ne b_X$ (guessing that the rest of their value is empty; with $a_X = b_X$ the value would be a block), and replaces every parametrised block $E_i$ by a fresh letter for its part, distinct parts getting distinct fresh letters. No values are chosen for the unknowns: the returned equation $U' = V'$ is over letters and variables only. Block compression in its basic form instead guesses the lengths $\ell_X$ and $r_X$ themselves.

## Depends on

- [Length-minimal solution of a word equation](length-minimal-solution.md)
- [Recompression algorithm for word equations](../recompression/recompression.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Section 4, "Maximal blocks": prefix–suffix structures, parametrised visible maximal blocks and $S$-coherent systems, with Algorithms 9–11 (WordtoDioph, CutPrefSuffImp, BlockCompImp) and Lemmas 13, 14 and 17
