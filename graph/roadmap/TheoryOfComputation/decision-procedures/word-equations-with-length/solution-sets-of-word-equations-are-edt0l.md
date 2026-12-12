# Solution sets of word equations with rational constraints are EDT0L

Let $A$ be a finite alphabet and $\Omega = \{X_1, \dots, X_k\}$ a finite set of variables. Let $U = V$ be a word equation over $(A, \Omega)$ and let $R_X \subseteq A^*$ be a regular language for each $X \in \Omega$ (rational constraints). A solution is a map $\sigma : \Omega \to A^*$ (empty words allowed) with $\sigma(U) = \sigma(V)$ and $\sigma(X) \in R_X$ for every $X$; it is encoded as $\mathrm{enc}(\sigma) = \sigma(X_1) \# \cdots \# \sigma(X_k)$ over $A \cup \{\#\}$ with a fresh letter $\#$. Then the language $\{\mathrm{enc}(\sigma) \mid \sigma \text{ a solution}\}$ is an EDT0L language. It is given effectively: the source's algorithm takes the equation and the constraints as input and computes a nondeterministic finite automaton over endomorphisms that defines the language.

## Depends on

- [EDT0L languages](edt0l-languages.md)
- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Ciobanu and Zetzsche state the first sentence as their Theorem 20, attribute it to Ciobanu, Diekert and Elder (2015), and cite Theorem 1 of the ICALP 2015 paper. In the ICALP version arXiv:1502.03426v3, Theorem 1 concerns equations over free groups in reduced words. Its Theorem 2 covers Boolean combinations of equations and rational constraints over free products whose factors include free monoids with an arbitrary involution, and states that a nondeterministic algorithm, using quasi-linear space in the input size, computes an NFA over endomorphisms that defines the solution set. The effectiveness claimed above is that algorithm's, not a deterministic procedure. Neither source writes out how the monoid case of Theorem 2 yields the statement above for equations without involution, and this page does not claim it; the statement is the one that the source of the decidability theorem for counting inequations uses.

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4: Theorem 20 and the paragraph before it.
- Laura Ciobanu, Volker Diekert and Murray Elder, "Solution sets for equations over free groups are EDT0L languages", Automata, Languages, and Programming (ICALP 2015), LNCS 9135, pp. 134–145, <https://doi.org/10.1007/978-3-662-47666-6_11>; arXiv:1502.03426v3, Introduction and main results: Theorems 1 and 2 (Theorem 2 is proved in Part II of that paper).
