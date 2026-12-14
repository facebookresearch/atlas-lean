# The LCTRS of a binary Post correspondence instance is locally confluent if and only if the instance has no solution

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of dominoes over $\{0, 1\}$ with nonempty words and $\alpha_i \neq \beta_i$ for at least one $i$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Then $\mathcal R_P$ is locally confluent, in the sense of [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md), if and only if $P$ has no [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md).

## Remarks

The source states: "We claim that $\mathcal R_P$ is locally confluent if and only if $P$ has no solution. The LCTRS $\mathcal R_P$ admits the constrained critical pair $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$ with $n \neq m$. The rules with left-hand sides $\mathsf{alpha}(n)$ and $\mathsf{beta}(n)$ give rise to further constrained critical pairs but these are harmless since for all $n, N > 0$ there are unique numbers $i$ and $m$ satisfying the constraint $[N \cdot m + i = n \wedge n > 0]$." and "Since we assume that $P$ is non-trivial, the latter happens for some $n > 0$. Hence all instances of the constrained critical pairs can only be joined if $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to^* \bot$ for all $n > 0$. Hence $\mathcal R_P$ is locally confluent if and only if $P$ has no solution." (p. 302).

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

- the list of all constrained critical pairs of $\mathcal R_P$: the source names the pair $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$ of the rule for $\mathsf{start}$ and its renamed copy, and says that the rules for $\mathsf{alpha}$ and $\mathsf{beta}$ "give rise to further constrained critical pairs but these are harmless";
- the step it gives for that: for all integers $n > 0$ and $N > 0$, exactly one $i \in \{1, \ldots, N\}$ and one integer $m$ satisfy $N \cdot m + i = n \wedge n > 0$, which the source states in one sentence, "for all $n, N > 0$ there are unique numbers $i$ and $m$ satisfying the constraint $[N \cdot m + i = n \wedge n > 0]$"; [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md) gives uniqueness among natural numbers only;
- a step that the source does not state, used in its last two sentences: if $n > 0$ represents a solution of $P$ and $n' > 0$ does not, then $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))$, which rewrites to $\top$, and $\mathsf{test}(\mathsf{alpha}(n'), \mathsf{beta}(n'))$, which rewrites to $\bot$, have no common reduct. Leads: [Uniqueness of normal forms under confluence](../../../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/eq.md), [Joinable states have equal normal forms under confluence](../../../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/eq-of-join.md), and the theorem that weakly orthogonal LCTRSs are confluent (Theorem 4 of C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", FroCoS 2013, p. 15 of the authors' copy), for the rules of $\mathcal R_P$ other than the rule for $\mathsf{start}$.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, [doi:10.1007/978-3-642-40885-4_24](https://doi.org/10.1007/978-3-642-40885-4_24); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.1, Definitions 1 and 2 and Theorem 4, pp. 14–15.
