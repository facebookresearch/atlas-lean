# All solutions of a one-variable word equation in near-linear time

A description of all solutions of a word equation with one variable is computed deterministically in time $O(n + \#_X \log n)$, where $n$ is the length of the equation and $\#_X$ the number of occurrences of the variable.

Let $\Gamma$ be an alphabet of constants whose letters are integers from $\{1, 2, \dots, (|\mathcal A| + |\mathcal B|)^k\}$ for a fixed $k$, so that pairs of letters are sorted by radix sort in linear time, and let $\mathcal A = \mathcal B$ be a one-variable word equation, $\mathcal A, \mathcal B \in (\Gamma \cup \{X\})^*$ with $|\mathcal A| + |\mathcal B| \ge 1$, with $n_{\mathcal A}$ and $n_{\mathcal B}$ occurrences of $X$ in $\mathcal A$ and in $\mathcal B$. There is a deterministic algorithm that outputs a description of all solutions $S$ of $\mathcal A = \mathcal B$ with $S(X) \ne \varepsilon$ and runs, counting word-RAM steps, in time

$$O\bigl(|\mathcal A| + |\mathcal B| + (n_{\mathcal A} + n_{\mathcal B})\log(|\mathcal A| + |\mathcal B|)\bigr).$$

The description is either the statement that every substitution with $S(X) \ne \varepsilon$ is a solution, or a finite list of positive integers $\ell_1, \dots, \ell_m$ together with finitely many pairs $(c_1, d_1), \dots, (c_p, d_p)$ of integers with $c_i \ge 0$ and $d_i \ge 1$, which list the lengths of the solutions: an integer $n \ge 1$ is the length of a solution with $S(X) \ne \varepsilon$ exactly when it is one of the $\ell_j$ or is $c_i + d_i \ell$ for some $i \le p$ and some $\ell \ge 1$, and each such length is the length of exactly one solution. An empty list with no pair says that the equation has no solution with $S(X) \ne \varepsilon$. The source states its running time without naming a machine model; of the word-RAM model its algorithm asks only that the assumption on the alphabet make radix sort run in linear time.

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The word-RAM model](../../../fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [One-variable solutions are powers of the first word](solutions-are-powers-of-the-first-word.md)
- [First and last letters of one-variable solutions](first-and-last-letters-of-a-solution.md)
- [Solutions that are powers of a single letter](single-letter-solutions-in-linear-time.md)
- [Cost bound for radix sort](../../../../ComputerScience/sorting-and-searching/radix-sort/radix-sort-time.md)

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Theorem 1 (p. 13) for the running time and the report of all solutions; Section 1 ("A Note on the Computational Model", pp. 4–5) and the footnote to Lemma 12 (p. 16) for the assumption on the alphabet and for what the source asks of the machine model; Section 2.1 (p. 5) for the cancellation rules, from which the case in which the two sides cancel follows, and for the exclusion of the substitution $S(X) = \varepsilon$; Section 2.2 (p. 7, "Weight") for the length a reported solution has in the input equation, the weights removed from $X$ plus the weight of the current solution, which turns the family of solutions $a^\ell$ of Lemma 11 (p. 15) into the lengths $c + d\ell$. Preprint: arXiv:1302.3481v2.
