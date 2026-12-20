# HyperLTL model checking is PSPACE-hard in the system size

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** There exist a fixed finite set $AP$ of atomic propositions and a fixed [HyperLTL](../hyperltl.md) formula $\psi$ over $AP$ of [alternation depth](../hyperctl-star.md) at least $1$ under Definition 1 of Clarkson et al. (where $\mathbf{U}$ and $\mathbf{R}$ count as additional alternations) such that deciding, for a given finite total [Kripke structure](../kripke-structures-with-initial-states.md) $K$ over $AP$ with a single initial state, whether $K$ satisfies $\psi$ is hard for [PSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) in the size of $K$ (Section 5.3, p. 12; Section 6, lower bounds in $|K|$ and Theorem 6, p. 14).

## Depends on

- [HyperLTL](../hyperltl.md)
- [HyperCTL*](../hyperctl-star.md)
- [Kripke structures with initial states](../kripke-structures-with-initial-states.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Model checking SecLTL is PSPACE-complete](secltl-model-checking-is-pspace-complete.md)
- [Encoding SecLTL into HyperCTL*](encoding-secltl-into-hyperctl-star.md)

## Remarks

The source's claims beyond the statement above. Clarkson et al.'s alternation depth (Section 6, Definition 1, p. 13 of the authors' proceedings copy and arXiv:1401.4492v2) counts both switches between $\exists$ and $\forall$ along a path of the syntax tree and occurrences of $\mathbf{U}$ and $\mathbf{R}$. For fixed HyperCTL* (and hence HyperLTL) specifications of Definition 1 alternation depth $0$, model checking is in [NLOGSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md) in the size of $K$ by [Space bounds for HyperCTL* model checking by levels of quantifiers](../space-bounds-for-hyperctl-star-model-checking.md) at level $1$, in the source at alternation depth $k = 0$ with $g_c(-1, y) = \log y$ (Section 6, Theorem 5, p. 13). The same NLOGSPACE upper bound in $|K|$ holds for HyperCTL* formulas with zero path-quantifier switches (a leading block of path quantifiers that are all universal or all existential, applied to a quantifier-free formula in which $\mathbf{U}$ may occur freely), even when occurrences of $\mathbf{U}$ or $\mathbf{R}$ give them positive Definition 1 alternation depth (Section 6, remark on efficiency, p. 14). For these formulas a matching NLOGSPACE lower bound follows from nonemptiness of nondeterministic Büchi automata (Section 6, lower bounds in $|K|$, p. 14). It does not carry over to alternation depth $0$: such a formula has no $\mathbf{U}$ and no $\mathbf{R}$, so on total structures a fixed one depends only on path prefixes of bounded length. Section 7 (p. 15) defines the fragment $\mathrm{HyperLTL}_2$ of HyperLTL formulas whose leading quantifier prefix has at most one switch between $\forall$ and $\exists$. Because HyperLTL is the prenex fragment of HyperCTL*, PSPACE-hardness in $|K|$ also holds for fixed HyperCTL* specifications of alternation depth at least $1$ (Section 5.3, p. 12; Section 6, p. 14).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:[10.1007/978-3-642-54792-8_15](https://doi.org/10.1007/978-3-642-54792-8_15); read in the authors' proceedings copy (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>) and in the companion extended version arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>), which share the same section, theorem and page numbers here: Section 5.3 (p. 12), Section 6, Definition 1 and Theorem 5 (p. 13), Section 6, lower bounds in $|K|$, Theorem 6 and remark on efficiency (p. 14), and Section 7 (p. 15).
