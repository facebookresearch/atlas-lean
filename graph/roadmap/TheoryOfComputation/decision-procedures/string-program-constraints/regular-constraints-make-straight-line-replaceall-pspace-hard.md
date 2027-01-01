# Regular constraints alone make straight-line replaceAll PSPACE-hard

Satisfiability of straight-line replaceAll constraints, with the alphabet given in the input, is PSPACE-hard already for formulas with no replaceAll at all, a conjunction of regular-expression memberships of one variable; so it is PSPACE-hard on each of the fragments bounded by the diamond index or the l-length.

Consider the class $\mathrm{SL}[\mathrm{replaceAll}]$ of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) over a finite alphabet $\Sigma$ given with the input, and its formulas

$$
x \in e_1 \wedge \cdots \wedge x \in e_n,
$$

with one variable $x$, regular expressions $e_1, \dots, e_n$ over $\Sigma$, and the empty relational constraint $\top$, the conjunction of no assignments, which is true. Such a formula is satisfiable if and only if $L(e_1) \cap \cdots \cap L(e_n) \neq \emptyset$, so deciding its satisfiability, given $\Sigma$ and $e_1, \dots, e_n$, is the nonemptiness problem for intersections of regular expressions, which is [PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)-hard; hence it is PSPACE-hard.

Such a formula has no replaceAll term, so it lies in the single-letter, constant-string and regular-expression cases, and its dependency graph $G_C$ has no edges, so its [diamond index and l-length](diamond-index-and-l-length.md) are $\mathrm{Idx}(G_C) = \mathrm{Len}(G_C) = 0$. Therefore, for every constant $c \ge 0$, satisfiability is PSPACE-hard for each of the following fragments of $\mathrm{SL}[\mathrm{replaceAll}]$:

1. the single-letter case with $\mathrm{Idx}(G_C) \le c$;
2. the constant-string case with $\mathrm{Len}(G_C) \le c$;
3. the regular-expression case with $\mathrm{Len}(G_C) \le 1$.

The PSPACE-hardness of the intersection problem, with the alphabet part of the input, is proved by Martens, Neven and Schwentick (Theorem 3.10(a)).

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [Diamond index and l-length of a replaceAll dependency graph](diamond-index-and-l-length.md)
- [The complexity class PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- Corollary 4.7 (Section 4) states that satisfiability is PSPACE-complete for each of the three fragments, for a constant $c$.
- For the lower bound the source uses the same reduction, starting from regular expressions over the fixed alphabet $\{0, 1\}$ (the paragraph after Corollary 4.7). It gives no proof or reference for the PSPACE-completeness of that intersection problem, and the proof cited above uses an alphabet that grows with the input.
- For the upper bound in the single-letter case, a constant bound on the diamond index keeps the set of regular constraints collected on each variable polynomial in the size of $C$, so that the procedure runs in polynomial space (Section 6.2.1, after Proposition 6.4). The arguments for the three fragments (Section 6.2.1, Appendix D and Appendix E) each count paths of $G_C$ with Proposition 4.5, which the source states without a proof; see the page on the [diamond index and l-length](diamond-index-and-l-length.md).
- In the regular-expression case, Section 8 treats patterns whose language does not contain $\varepsilon$ and says that the remaining patterns are handled by a similar but more technical argument; for patterns whose language contains both $\varepsilon$ and a nonempty word the construction is only sketched.

The membership of these fragments in PSPACE is therefore not stated above.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 4, Corollary 4.7 and the paragraph after it (the reduction above); for the remarks, Section 6.2.1 (Proposition 6.4 and its proof), Section 8 (opening paragraphs), and Appendices D and E.
- W. Martens, F. Neven and T. Schwentick, "Complexity of decision problems for XML schemas and chain regular expressions", SIAM Journal on Computing 39(4), 2009, pp. 1486–1530, doi:[10.1137/080743457](https://doi.org/10.1137/080743457); read in the authors' preprint, <https://www.theoinf.uni-bayreuth.de/pool/documents/Paper2006-10/Paper2009/Complexity_of_Decision_Problems_for_XML_Schemas_preprint.pdf>, whose numbering is used: Definition 2.3 (the intersection problem, for an arbitrary number of expressions), Theorem 2.5 (corridor tiling is PSPACE-complete, which the paper credits to B. S. Chlebus, "Domino-tiling games", Journal of Computer and System Sciences 32(3), 1986, pp. 374–392) and Theorem 3.10(a) with its proof (intersection is PSPACE-hard, indeed PSPACE-complete, for one-unambiguous regular expressions, by a reduction from corridor tiling).
