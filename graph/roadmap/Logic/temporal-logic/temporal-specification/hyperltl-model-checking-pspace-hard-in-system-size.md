# HyperLTL model checking is PSPACE-hard in the system size

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** There is a fixed [HyperLTL](hyperltl.md) formula $\psi$ of [alternation depth](hyperctl-star.md) at least $1$ such that deciding, for a given finite total [Kripke structure](kripke-structures-with-initial-states.md) $K$ with a single initial state, whether $K$ satisfies $\psi$ is hard for [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) in the size of $K$.

## Depends on

- [HyperLTL](hyperltl.md)
- [HyperCTL*](hyperctl-star.md)
- [Kripke structures with initial states](kripke-structures-with-initial-states.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Model checking SecLTL is PSPACE-complete](secltl-model-checking-is-pspace-complete.md)
- [Encoding SecLTL into HyperCTL*](encoding-secltl-into-hyperctl-star.md)

## Remarks

The source's claims beyond the statement above. For fixed HyperCTL* (and hence HyperLTL) specifications of alternation depth $0$, model checking is in [NLOGSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md) in the size of $K$ by [Complexity of HyperCTL* model checking](model-checking-hyperctl-star-by-alternation-depth.md) at alternation depth $k = 0$ with $g_c(-1, y) = \log y$ (Section 6, Theorem 5, p. 13 of the authors' proceedings copy and arXiv:1401.4492v2), and a matching NLOGSPACE lower bound follows from nonemptiness of nondeterministic Büchi automata (Section 6, lower bounds in $|K|$, p. 14). The same NLOGSPACE upper bound in $|K|$ holds for HyperCTL* formulas made of a block of path quantifiers that are all universal or all existential, applied to a quantifier-free formula in which until may occur freely (Section 6, remark on efficiency, p. 14). Because HyperLTL is the prenex fragment of HyperCTL*, PSPACE-hardness in $|K|$ also holds for fixed HyperCTL* specifications of alternation depth at least $1$ (Section 5.3, p. 12; Section 6, p. 14).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:[10.1007/978-3-642-54792-8_15](https://doi.org/10.1007/978-3-642-54792-8_15); read in the authors' proceedings copy (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>) and in the companion extended version arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>), which share the same section, theorem and page numbers here: Section 5.3 (p. 12), Section 6, Definition 1 and Theorem 5 (p. 13), and Section 6, lower bounds in $|K|$, Theorem 6 and remark on efficiency (p. 14).
