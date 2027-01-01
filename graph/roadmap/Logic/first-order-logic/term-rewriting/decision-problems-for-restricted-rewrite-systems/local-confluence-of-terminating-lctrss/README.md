# Local confluence of terminating LCTRSs

For finite terminating term rewriting systems confluence is decidable by joinability of critical pairs ([Critical pair lemma](../../../automated-deduction/critical-pair-lemma.md)). For logically constrained term rewriting systems, local confluence and confluence of terminating systems are undecidable, already for constraints in linear integer arithmetic, a decidable theory: a rule may introduce a variable that occurs only in its right-hand side and its constraint, so that one term has infinitely many reducts, and a Post correspondence instance is reduced to such a system.

- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Constrained critical pair lemma](constrained-critical-pair-lemma.md)
- [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md)
- [Parallel rewriting for an LCTRS](parallel-rewriting-for-lctrs.md)
- [Weakly orthogonal LCTRSs are confluent](weakly-orthogonal-lctrss-are-confluent.md)
- [The number of a string over the indices 1 to N](number-of-an-index-string.md)
- [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md)
- [Positive-remainder division of positive integers is unique](unique-positive-remainder-division.md)
- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Constrained critical pairs of the LCTRS of a binary Post correspondence instance](constrained-critical-pairs-of-lctrs-of-binary-pcp.md)
- [A test term of the LCTRS of a binary Post correspondence instance rewrites to ⊤ if its number represents a solution and to ⊥ otherwise](test-terms-of-the-lctrs-of-a-binary-pcp-instance.md)
- [Recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss/README.md)
- [The rules of the LCTRS of a binary Post correspondence instance are oriented by the recursive path ordering](rpo-orientation-of-the-pcp-lctrs.md)
- [The LCTRS of a binary Post correspondence instance is terminating](lctrs-of-a-binary-pcp-instance-is-terminating.md)
- [The LCTRS of a binary Post correspondence instance is locally confluent if and only if the instance has no solution](local-confluence-iff-no-pcp-solution.md)
- [Local confluence of terminating LCTRSs is undecidable](local-confluence-of-terminating-lctrss-is-undecidable.md)
- [Confluence of terminating LCTRSs is undecidable](confluence-of-terminating-lctrss-is-undecidable.md)

The system of an instance $P$ has a rule $\mathsf{start} \to \mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))\ [n > 0]$, rules that unfold a number $n$ into the two words of the index string it represents, and rules that compare the two words; it is terminating, and it is locally confluent exactly when $P$ has no solution.

## Sources

J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF: Sections 1 and 3, Section 4 (Definition 2, Lemma 1 and Example 3), Section 6 (Definition 7) and Section 7, pp. 298, 301–305, 309 and 313. Section 3 of [arXiv:2402.13552v5](https://arxiv.org/abs/2402.13552v5), the extended version that the paper cites, has the same text.

J. Schöpf and A. Middeldorp, "Confluence Criteria for Logically Constrained Rewrite Systems", in B. Pientka and C. Tinelli (eds.), *Automated Deduction – CADE 29*, Lecture Notes in Artificial Intelligence 14132, Springer, 2023, pp. 474–490, [doi:10.1007/978-3-031-38499-8_27](https://doi.org/10.1007/978-3-031-38499-8_27); read in the publisher's open-access PDF: Section 2, pp. 475–476, Section 3 (Definitions 2 and 4 and Theorem 1), pp. 477 and 479, and Section 4 (Definition 7), p. 483.

S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30): Sections 2 to 4, pp. 30:2–30:8.

C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections: Section 6, pp. 14–16, and Appendix A.3, pp. 23–27.
