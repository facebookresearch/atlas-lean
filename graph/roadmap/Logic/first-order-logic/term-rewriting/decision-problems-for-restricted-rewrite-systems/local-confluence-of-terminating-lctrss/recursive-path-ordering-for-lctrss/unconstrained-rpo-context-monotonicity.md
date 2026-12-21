# Context monotonicity of the unconstrained LCTRS recursive path ordering on non-ground-logical terms

Let $>$ be the strict ordering of the [unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md) over a many-sorted LCTRS signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$. Let $s, t \in \mathcal T(\mathcal F, \mathcal V)$ be terms of the same sort such that $s > t$ and $s \notin \mathcal T(\mathcal F_{th}, \emptyset)$ (that is, $s$ is not a ground logical term). Then $C[s] > C[t]$ for every single-hole context $C$ over $\mathcal F$ and $\mathcal V$ whose hole has the sort of $s$.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md)

## Proof depends on

- [Equivalence, transitivity and compatibility of the unconstrained LCTRS recursive path ordering](unconstrained-rpo-compatibility.md)

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 2.2, p. 3 (contexts), and Appendix A.3, Lemma 10, p. 26.
