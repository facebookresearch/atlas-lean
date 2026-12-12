# Regular constraints alone make straight-line replaceAll PSPACE-hard

Satisfiability of straight-line replaceAll constraints is PSPACE-hard already for formulas with no replaceAll at all, a conjunction of regular-expression memberships of one variable over a two-letter alphabet; so it is PSPACE-hard on each of the fragments bounded by the diamond index or the l-length.

Consider the class $\mathrm{SL}[\mathrm{replaceAll}]$ of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) over the alphabet $\Sigma = \{0, 1\}$, and its formulas

$$
x \in e_1 \wedge \cdots \wedge x \in e_n,
$$

with one variable $x$, regular expressions $e_1, \dots, e_n$ over $\{0, 1\}$ given in the input, and an empty relational constraint. Such a formula is satisfiable if and only if $L(e_1) \cap \cdots \cap L(e_n) \neq \emptyset$, so deciding its satisfiability is the nonemptiness problem for intersections of regular expressions over $\{0, 1\}$, which is [PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)-complete; hence it is PSPACE-hard.

Such a formula has no replaceAll term, so it lies in the single-letter, constant-string and regular-expression cases, and its dependency graph $G_C$ has no edges, so its [diamond index and l-length](diamond-index-and-l-length.md) are $\mathrm{Idx}(G_C) = \mathrm{Len}(G_C) = 0$. Therefore, for every constant $c \ge 0$, satisfiability is PSPACE-hard for each of the following fragments of $\mathrm{SL}[\mathrm{replaceAll}]$:

1. the single-letter case with $\mathrm{Idx}(G_C) \le c$;
2. the constant-string case with $\mathrm{Len}(G_C) \le c$;
3. the regular-expression case with $\mathrm{Len}(G_C) \le 1$.

The source takes the PSPACE-completeness of the intersection problem as known.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [Diamond index and l-length of a replaceAll dependency graph](diamond-index-and-l-length.md)
- [The complexity class PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Corollary 4.7 (Section 4): "The satisfiability problem is PSPACE-complete for the following fragments of SL[replaceAll]: the single-letter case, plus the condition that the diamond indices of the dependency graphs are bounded by a constant c, the constant-string case, plus the condition that the l-lengths of the dependency graphs are bounded by a constant c, the regular-expression case, plus the condition that the l-lengths of the dependency graphs are at most 1." For the single-letter case (Section 6.2.1, after Proposition 6.4): "if the diamond index of $G_C$ is bounded by a constant c, then the cardinalities of E(x) become polynomial in the size of C and we obtain a polynomial space decision procedure." For the regular-expression case (Section 8): "For simplicity of presentation, we assume $\varepsilon \notin L(e_0)$. The case that $\varepsilon \in L(e_0)$ can be dealt with in a slightly more technical albeit similar way." The polynomial-space arguments for the three fragments (Section 6.2.1, Appendix D and Appendix E) each count paths of $G_C$ with Proposition 4.5, quoted on the page on the [diamond index and l-length](diamond-index-and-l-length.md), which the source states without a proof; and for patterns whose language contains both $\varepsilon$ and a nonempty word, the construction they analyse is only sketched. The membership of these fragments in PSPACE is therefore not stated above.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 4, Corollary 4.7 and the paragraph after it (the lower bound, by the reduction above); for the remarks, Section 6.2.1 (Proposition 6.4 and its proof), Section 8 (opening paragraphs), and Appendices D and E.
