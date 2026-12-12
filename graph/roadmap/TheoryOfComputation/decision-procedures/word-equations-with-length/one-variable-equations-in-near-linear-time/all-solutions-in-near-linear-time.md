# All solutions of a one-variable word equation in near-linear time

A description of all solutions of a word equation with one variable is computed deterministically in time $O(n + \#_X \log n)$, where $n$ is the length of the equation and $\#_X$ the number of occurrences of the variable.

Let $\Gamma$ be an alphabet of constants whose letters are integers from $\{1, 2, \dots, (|\mathcal A| + |\mathcal B|)^c\}$ for a fixed $c$, so that pairs of letters are sorted by radix sort in linear time, and let $\mathcal A = \mathcal B$ be a one-variable word equation, $\mathcal A, \mathcal B \in (\Gamma \cup \{X\})^*$ with $|\mathcal A| + |\mathcal B| \ge 1$, with $n_{\mathcal A}$ and $n_{\mathcal B}$ occurrences of $X$ in $\mathcal A$ and in $\mathcal B$. There is a deterministic algorithm that reports all solutions $S$ of $\mathcal A = \mathcal B$ with $S(X) \ne \varepsilon$ and runs in time

$$O\bigl(|\mathcal A| + |\mathcal B| + (n_{\mathcal A} + n_{\mathcal B})\log(|\mathcal A| + |\mathcal B|)\bigr).$$

The algorithm first brings the equation to its [normal form](normal-form.md). If the two sides cancel to the empty word, every substitution is a solution, and that is what is reported; if the cancellation leaves an equation with no solution, nothing is reported. Otherwise the equation has the form $A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}}$, each solution is determined by the length of $S(X)$, and the substitutions reported are those of the form $S(X) = a^\ell$ for a letter $a$ of the equation the algorithm currently holds, each paired with the weights that turn $\ell$ into the length of the corresponding solution of the input equation; a case in which every such substitution is a solution is reported as that case rather than enumerated.

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [One-variable solutions are powers of the first word](solutions-are-powers-of-the-first-word.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [First and last letters of one-variable solutions](first-and-last-letters-of-a-solution.md)
- [Solutions that are powers of a single letter](single-letter-solutions-in-linear-time.md)
- [Cost bound for radix sort](../../../../ComputerScience/sorting-and-searching/radix-sort/radix-sort-time.md)

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Theorem 1 (p. 13) for the running time and the report of all solutions; Section 1 ("A Note on the Computational Model", p. 4) and the footnote to Lemma 12 (p. 16) for the assumption on the alphabet; Section 2.1 (p. 5) for the exclusion of the substitution $S(X) = \varepsilon$; Section 2.2 (p. 6, "Weight") for reporting a solution by its length. Preprint: arXiv:1302.3481v2.
