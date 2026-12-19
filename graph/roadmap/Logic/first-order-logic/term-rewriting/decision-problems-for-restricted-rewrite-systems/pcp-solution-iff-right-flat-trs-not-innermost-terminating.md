# A Post correspondence instance has a solution if and only if its right-flat rewrite system is not innermost terminating

**Lemma (Barguñó, Godoy, Huntingford and Tiwari).** Let $\Gamma$ be a finite alphabet, let $P = ((u_1, v_1), \dots, (u_n, v_n))$ ($n \ge 1$) be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\Gamma$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), let $X$ be a set of variables containing three distinct variables $x, y, z$, and let $\Sigma_\Gamma$ and $R_P$ be [the right-flat term rewriting system of $P$](right-flat-trs-of-a-pcp-instance.md). Then $R_P$ is a finite [right-flat term rewriting system](right-flat-term-rewriting-system.md) over $\Sigma_\Gamma$, and $P$ is a [solvable instance of the Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) (that is, $P$ has a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)) if and only if $R_P$ is not [innermost terminating](innermost-rewriting-and-innermost-termination.md) on $T(\Sigma_\Gamma, X)$ (Section 8, proof of Theorem 8.3, p. 19 of the source).

## Remarks

In the proof of Theorem 8.3 (p. 19), the source notes that $R$ is right-flat and asserts that the Post correspondence instance has a solution if and only if $R$ is innermost non-terminating, without writing out the intermediate steps. At the opening of Section 8 (p. 16), the source defines the Post correspondence problem restricted to nonempty strings as asking, for $n$ pairs $\langle u_1, v_1 \rangle, \dots, \langle u_n, v_n \rangle$ with $u_i \neq \lambda$ and $v_i \neq \lambda$, whether there exist $k > 0$ and indices $i_1, \dots, i_k \in \{1, \dots, n\}$ such that $u_{i_1} \cdots u_{i_k} = v_{i_1} \cdots v_{i_k}$; the page reads such an index sequence as a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of the list $P$.

## Depends on

- [The right-flat term rewriting system of a Post correspondence instance](right-flat-trs-of-a-pcp-instance.md)
- [Right-flat term rewriting system](right-flat-term-rewriting-system.md)
- [Innermost rewriting and innermost termination](innermost-rewriting-and-innermost-termination.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1-20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF (identical to [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3), with the journal's page numbers): Section 8, p. 16 (Post correspondence problem restricted to nonempty strings) and p. 19 (proof of Theorem 8.3: right-flatness of $R$ and the equivalence with innermost non-termination).
