# Termination of an LCTRS by the recursive path ordering

Let $\mathcal R$ be a [logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md) over a many-sorted signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$. Suppose there exist a well-founded strict [partial ordering](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $>_\iota$ on the domain $\mathcal I_\iota$ of every theory sort $\iota$ and a well-founded strict partial ordering $\triangleright$ on $\mathcal F_{te} \setminus \mathcal F_{th}$ such that $\ell \succ r\ [\varphi]$ holds in the resulting [recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss.md) for every rule $\ell \to r\ [\varphi] \in \mathcal R$. Then $\mathcal R$ is terminating: its rewrite relation $\to_{\mathcal R}$ (rule steps and calculation steps together) admits no infinite chain $t_0 \to_{\mathcal R} t_1 \to_{\mathcal R} t_2 \to_{\mathcal R} \cdots$ of terms in $\mathcal T(\mathcal F, \mathcal V)$.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss.md)
- [Partially ordered set](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

- [Unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md)
- [Equivalence, transitivity and compatibility of the unconstrained LCTRS recursive path ordering](unconstrained-rpo-compatibility.md)
- [The unconstrained LCTRS recursive path ordering is well-founded](unconstrained-rpo-is-well-founded.md)
- [Calculation steps are contained in the unconstrained RPO equivalence](calculation-steps-preserve-unconstrained-rpo-equivalence.md)
- [Respecting instances of constrained RPO steps are ordered by the unconstrained RPO](constrained-rpo-implies-unconstrained-rpo-on-instances.md)
- [Context monotonicity of the unconstrained LCTRS recursive path ordering on non-ground-logical terms](unconstrained-rpo-context-monotonicity.md)

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: front page (Rectifications, correcting the typo $l \succsim r$ to $l \succ r$), Section 6.2, Theorem 5, p. 16, and Appendix A.3, Theorem 5, p. 27.
- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 2, p. 30:3 (termination of $\to_{\mathsf{calc}}$), and Section 3, Lemma 15, p. 30:6.
