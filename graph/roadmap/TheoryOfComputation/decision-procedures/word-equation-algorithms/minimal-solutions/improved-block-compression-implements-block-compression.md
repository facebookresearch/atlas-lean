# Improved block compression implements block compression

Improved block compression never turns an unsatisfiable word equation into a satisfiable one, and, with the choices read off a nonerasing solution, it returns the equation that block compression in its basic form returns for that solution, up to renaming letters.

Let $U = V$ be a word equation over letters $\Gamma$ and variables $\mathcal{X}$, and run [improved block compression](improved-block-compression.md) on it.

1. (Soundness) Whatever the choices, if the returned equation $U' = V'$ has a solution, then $U = V$ has a solution.
2. (Completeness) Let $\sigma$ be a nonerasing solution of $U = V$. For each variable $X$ occurring in $UV$ let $a_X$ and $b_X$ be the first and last letters of $\sigma(X)$, $\ell_X$ the length of the maximal $a_X$-prefix of $\sigma(X)$ and, when $\sigma(X) \notin a_X^+$, $r_X$ the length of its maximal $b_X$-suffix. Choose the prefix–suffix structure that $\sigma$ is coherent with, the partition of the $\sigma$-coherent system $D_\sigma$, and the deletion of exactly those $X$ with $\sigma(X) = a_X^{\ell_X} b_X^{r_X}$. Then $x_X = \ell_X$, $y_X = r_X$ is a natural solution of $D_\sigma$, so the run is not rejected, and the returned equation is, up to a bijective renaming of letters, the equation returned by block compression in its basic form, as described for the [recompression algorithm](../recompression/recompression.md), when cutting prefixes and suffixes replaces every occurrence of each $X$ by $a_X^{\ell_X} X b_X^{r_X}$, or by $a_X^{\ell_X}$ when $\sigma(X) \in a_X^+$, and removes the same variables.

## Depends on

- [Improved block compression](improved-block-compression.md)
- [Recompression algorithm for word equations](../recompression/recompression.md)

## Proof depends on

- [Recompression operations are sound](../recompression/recompression-operations-are-sound.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 18 and its proof, with Lemmas 14, 16 and 17 (Section 4, "Maximal blocks"), and Lemmas 7 and 8 (Section 2) for block compression in its basic form
