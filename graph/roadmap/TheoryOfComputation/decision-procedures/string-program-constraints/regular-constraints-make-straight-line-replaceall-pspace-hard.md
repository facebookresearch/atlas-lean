# Regular constraints alone make straight-line replaceAll PSPACE-hard

Satisfiability of straight-line replaceAll constraints, with the alphabet given in the input, is PSPACE-hard already for formulas with no replaceAll at all, a conjunction of regular-expression memberships of one variable; so it is PSPACE-hard on each of the fragments bounded by the diamond index or the l-length.

Consider the class $\mathrm{SL}[\mathrm{replaceAll}]$ of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) over a finite alphabet $\Sigma$ given with the input, and its formulas

$$
x \in e_1 \wedge \cdots \wedge x \in e_n,
$$

with one variable $x$, regular expressions $e_1, \dots, e_n$ over $\Sigma$, and an empty relational constraint. Such a formula is satisfiable if and only if $L(e_1) \cap \cdots \cap L(e_n) \neq \emptyset$, so deciding its satisfiability, given $\Sigma$ and $e_1, \dots, e_n$, is the nonemptiness problem for intersections of regular expressions, which is [PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)-hard; hence it is PSPACE-hard.

Such a formula has no replaceAll term, so it lies in the single-letter, constant-string and regular-expression cases, and its dependency graph $G_C$ has no edges, so its [diamond index and l-length](diamond-index-and-l-length.md) are $\mathrm{Idx}(G_C) = \mathrm{Len}(G_C) = 0$. Therefore, for every constant $c \ge 0$, satisfiability is PSPACE-hard for each of the following fragments of $\mathrm{SL}[\mathrm{replaceAll}]$:

1. the single-letter case with $\mathrm{Idx}(G_C) \le c$;
2. the constant-string case with $\mathrm{Len}(G_C) \le c$;
3. the regular-expression case with $\mathrm{Len}(G_C) \le 1$.

The PSPACE-hardness of the intersection problem is proved by Martens, Neven and Schwentick already for one-unambiguous regular expressions, by a reduction from corridor tiling whose alphabet grows with the input.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [Diamond index and l-length of a replaceAll dependency graph](diamond-index-and-l-length.md)
- [The complexity class PSPACE](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. On the lower bound (Section 4, the paragraph after Corollary 4.7): "The PSPACE lower-bound follows from the observation that nonemptiness of the intersection of the regular expressions $e_1, \cdots, e_n$ over the alphabet $\{0, 1\}$, which is a PSPACE-complete problem, can be reduced to the satisfiability of the formula $x \in e_1 \wedge \cdots \wedge x \in e_n$, which falls into all fragments of SL[replaceAll] specified in Corollary 4.7." The source gives no proof or reference for the case of the fixed alphabet $\{0, 1\}$, and the proof cited above uses an alphabet that grows with the input. Corollary 4.7 (Section 4): "The satisfiability problem is PSPACE-complete for the following fragments of SL[replaceAll]: the single-letter case, plus the condition that the diamond indices of the dependency graphs are bounded by a constant c, the constant-string case, plus the condition that the l-lengths of the dependency graphs are bounded by a constant c, the regular-expression case, plus the condition that the l-lengths of the dependency graphs are at most 1." For the single-letter case (Section 6.2.1, after Proposition 6.4): "if the diamond index of $G_C$ is bounded by a constant c, then the cardinalities of E(x) become polynomial in the size of C and we obtain a polynomial space decision procedure." For the regular-expression case (Section 8): "For simplicity of presentation, we assume $\varepsilon \notin L(e_0)$. The case that $\varepsilon \in L(e_0)$ can be dealt with in a slightly more technical albeit similar way." The polynomial-space arguments for the three fragments (Section 6.2.1, Appendix D and Appendix E) each count paths of $G_C$ with Proposition 4.5, quoted on the page on the [diamond index and l-length](diamond-index-and-l-length.md), which the source states without a proof; and for the regular-expression fragment, the construction of Section 8 for patterns whose language contains both $\varepsilon$ and a nonempty word is only sketched. The membership of these fragments in PSPACE is therefore not stated above.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 4, Corollary 4.7 and the paragraph after it (the reduction above); for the remarks, Section 6.2.1 (Proposition 6.4 and its proof), Section 8 (opening paragraphs), and Appendices D and E.
- W. Martens, F. Neven and T. Schwentick, "Complexity of decision problems for XML schemas and chain regular expressions", SIAM Journal on Computing 39(4), 2009, pp. 1486–1530, doi:[10.1137/080743457](https://doi.org/10.1137/080743457); read in the authors' preprint, <https://www.theoinf.uni-bayreuth.de/pool/documents/Paper2006-10/Paper2009/Complexity_of_Decision_Problems_for_XML_Schemas_preprint.pdf>, whose numbering is used: Definition 2.3 (the intersection problem, for an arbitrary number of expressions), Theorem 2.5 (corridor tiling is PSPACE-complete, which the paper credits to B. S. Chlebus, "Domino-tiling games", Journal of Computer and System Sciences 32(3), 1986, pp. 374–392) and Theorem 3.10(a) with its proof (intersection is PSPACE-hard, indeed PSPACE-complete, for one-unambiguous regular expressions, by a reduction from corridor tiling).
