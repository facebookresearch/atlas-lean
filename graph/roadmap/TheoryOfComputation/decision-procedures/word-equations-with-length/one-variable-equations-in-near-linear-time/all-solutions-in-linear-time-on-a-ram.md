# All solutions of a one-variable word equation in linear time on a RAM

In the RAM model, a description of all solutions of a word equation with one variable is computed deterministically in time $O(n)$, where $n$ is the length of the equation.

Let $\Gamma$ be an alphabet of constants whose letters are integers from $\{1, 2, \dots, (|\mathcal A| + |\mathcal B|)^k\}$ for a fixed $k$, so that radix sort applies, and let $\mathcal A = \mathcal B$ be a one-variable word equation, $\mathcal A, \mathcal B \in (\Gamma \cup \{X\})^*$. In the word-RAM model, which the source calls the RAM model and whose flexibility it needs for constant-time range minimum queries, there is a deterministic algorithm that outputs a description of all solutions $S$ of $\mathcal A = \mathcal B$ with $S(X) \ne \varepsilon$, of the form that [the near-linear algorithm](all-solutions-in-near-linear-time.md) outputs, and runs in time

$$O(|\mathcal A| + |\mathcal B|).$$

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [All solutions of a one-variable word equation in near-linear time](all-solutions-in-near-linear-time.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The word-RAM model](../../../fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [One-variable solutions are powers of the first word](solutions-are-powers-of-the-first-word.md)
- [First and last letters of one-variable solutions](first-and-last-letters-of-a-solution.md)
- [Solutions that are powers of a single letter](single-letter-solutions-in-linear-time.md)
- [Cost bound for radix sort](../../../../ComputerScience/sorting-and-searching/radix-sort/radix-sort-time.md)
- [Suffix array](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md)
- [Longest common prefix length](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/lcp.md)

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Abstract and Section 1.2.1 (p. 3) for the linear running time in the RAM model, Section 1 ("A Note on the Computational Model", pp. 4–5) for the suffix array, the longest-common-prefix structure and the range minimum queries on them, and Section 4 (pp. 18–47), whose subsections 4.1–4.5 carry the analysis and the four changes that give the linear time: a system of several equations in place of one, the solutions that become small, a storage in which every explicit word is kept as a factor of a long one, and a testing procedure whose cost on short words is accounted for separately. Preprint: arXiv:1302.3481v2.
