# The LCTRS of a binary Post correspondence instance is locally confluent if and only if the instance has no solution

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of $N \ge 1$ [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{0, 1\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) and $\alpha_i \neq \beta_i$ for at least one $i \in \{1, \ldots, N\}$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Then $\mathcal R_P$ is locally confluent, in the sense of [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md), if and only if $P$ has no [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md).

## Remarks

The source asserts this equivalence in the proof of its Theorem 1 (p. 302): $\mathcal R_P$ admits the constrained critical pair $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$ with distinct variables $n$ and $m$, the additional constrained critical pairs from the rules for $\mathsf{alpha}(n)$ and $\mathsf{beta}(n)$ do not obstruct joinability by the uniqueness of $i$ and $m$ satisfying $[N \cdot m + i = n \wedge n > 0]$, and because $P$ is nontrivial some $n > 0$ does not represent a solution, so all instances of the constrained critical pairs can be joined only if $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to_{\mathcal R_P}^* \bot$ for every $n > 0$.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Constrained critical pair lemma](constrained-critical-pair-lemma.md)
- [Constrained critical pairs of the LCTRS of a binary Post correspondence instance](constrained-critical-pairs-of-lctrs-of-binary-pcp.md)
- [Positive-remainder division of positive integers is unique](unique-positive-remainder-division.md)
- [A test term of the LCTRS of a binary Post correspondence instance rewrites to ⊤ if its number represents a solution and to ⊥ otherwise](test-terms-of-the-lctrs-of-a-binary-pcp-instance.md)
- [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md)
- [Weakly orthogonal LCTRS](weakly-orthogonal-lctrs.md)
- [Weakly orthogonal LCTRSs are confluent](weakly-orthogonal-lctrss-are-confluent.md)
- [Joinable states have equal normal forms under confluence](../../../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/eq-of-join.md)

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302.
