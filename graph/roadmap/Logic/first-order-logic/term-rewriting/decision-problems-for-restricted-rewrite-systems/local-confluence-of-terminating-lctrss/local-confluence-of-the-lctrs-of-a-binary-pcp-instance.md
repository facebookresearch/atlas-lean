# The LCTRS of a binary Post correspondence instance is locally confluent if and only if the instance has no solution

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of dominoes over $\{0, 1\}$ with nonempty words and $\alpha_i \neq \beta_i$ for at least one $i$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Then $\mathcal R_P$ is locally confluent, in the sense of [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md), if and only if $P$ has no [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md).

## Remarks

The source asserts the equivalence in the proof of its Theorem 1 and argues as follows (p. 302). Among the constrained critical pairs of $\mathcal R_P$ is $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$; the source adds $n \neq m$. The rules whose left-hand sides are $\mathsf{alpha}(n)$ and $\mathsf{beta}(n)$ produce more constrained critical pairs, which do no harm because, whenever $n, N > 0$, exactly one pair of numbers $i$ and $m$ satisfies $[N \cdot m + i = n \wedge n > 0]$. As a consequence of the way the rules for $\mathsf{test}$ are built, $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))$ rewrites in some number of steps to $\top$ when the string that $n$ represents is a solution of $P$, and to $\bot$ when it is not, and since $P$ is nontrivial the second case occurs for some $n > 0$. So the instances of the constrained critical pairs are all joinable only if $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))$ rewrites to $\bot$ for every $n > 0$, which gives the equivalence.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Constrained critical pair lemma](constrained-critical-pair-lemma.md)
- [A test term of the LCTRS of a binary Post correspondence instance rewrites to ⊤ if its number represents a solution and to ⊥ otherwise](test-terms-of-the-lctrs-of-a-binary-pcp-instance.md)
- [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md)

## Expansion

The source's argument (p. 302) uses three steps that none of the pages listed above gives, and a good expansion adds a page for each:

- a list of every constrained critical pair of $\mathcal R_P$: the source names $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$, the pair of the rule for $\mathsf{start}$ and its renamed copy, and says only that the further constrained critical pairs from the rules for $\mathsf{alpha}$ and $\mathsf{beta}$ do no harm;
- the step it gives for that: for all integers $n > 0$ and $N > 0$, exactly one $i \in \{1, \ldots, N\}$ and one integer $m$ satisfy $N \cdot m + i = n \wedge n > 0$, which the source states in one sentence (p. 302); [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md) gives uniqueness among natural numbers only;
- a step that the source does not state, used in its last two sentences: if $n > 0$ represents a solution of $P$ and $n' > 0$ does not, then $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))$, which rewrites to $\top$, and $\mathsf{test}(\mathsf{alpha}(n'), \mathsf{beta}(n'))$, which rewrites to $\bot$, have no common reduct. Leads: [Uniqueness of normal forms under confluence](../../../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/eq.md), [Joinable states have equal normal forms under confluence](../../../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/eq-of-join.md), and the theorem that weakly orthogonal LCTRSs are confluent (Theorem 4 of C. Kop and N. Nishida, *Term Rewriting with Logical Constraints*, FroCoS 2013, p. 15 of the authors' copy), for the rules of $\mathcal R_P$ other than the rule for $\mathsf{start}$.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, [doi:10.1007/978-3-642-40885-4_24](https://doi.org/10.1007/978-3-642-40885-4_24); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.1, Definitions 1 and 2 and Theorem 4, pp. 14–15.
