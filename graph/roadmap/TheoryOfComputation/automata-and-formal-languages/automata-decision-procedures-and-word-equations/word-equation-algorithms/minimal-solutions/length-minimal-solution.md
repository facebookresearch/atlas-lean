# Length-minimal solution of a word equation

A nonerasing solution of a word equation is length-minimal when no other nonerasing solution has a shorter solution word. Size and periodicity bounds for word equations are stated for these solutions.

Let $A$ be a finite alphabet of letters and $\mathcal{X}$ a finite set of variables disjoint from $A$. A word equation $U = V$ is a pair of words $U, V \in (A \cup \mathcal{X})^*$, and its size is $n = |U| + |V|$. A substitution is a monoid morphism $\sigma : (A \cup \mathcal{X})^* \to A^*$ with $\sigma(a) = a$ for every $a \in A$; it is a solution of $U = V$ when $\sigma(U) = \sigma(V)$, and the word $\sigma(U)$ is then its solution word.

A solution $\sigma$ is nonerasing when $\sigma(X) \neq \varepsilon$ for every variable $X$ that occurs in $UV$; variables not occurring in $UV$ are sent to $\varepsilon$ by convention. A nonerasing solution $\sigma$ is length-minimal when

$$
|\sigma(U)| \le |\sigma'(U)| \quad \text{for every nonerasing solution } \sigma' \text{ of } U = V .
$$

The length of a length-minimal solution, usually written $N$, is $|\sigma(U)|$.

## Expansion

Statement prerequisites:

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Background

- [Exists satisfies iff erase Vars](../part-01/exists-satisfies-iff-erase-vars.md)
- [Exists is Length Minimal iff](../part-01/exists-is-length-minimal-iff.md)
- [Finite is Length Minimal](../part-01/finite-is-length-minimal.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Section 2 (paragraphs defining substitutions, solutions and length-minimal solutions, with the exclusion of erasing solutions and the reduction to it)
- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95 (2017), https://doi.org/10.4230/LIPIcs.ICALP.2017.95 (journal version: Journal of Computer and System Sciences 123 (2022), 122–142, https://doi.org/10.1016/j.jcss.2021.08.001), Section 2, "Notions"
