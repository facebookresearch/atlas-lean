# Infinite Post correspondence reduces to the existence of an ω-rational continuity point

There is a total computable injective map on natural-number codes reducing the infinite Post correspondence problem in a regular ω-language to nonemptiness of the continuity set of an ω-rational function. Its output on an instance $I=((u_1,\dots,u_m),(v_1,\dots,v_m),\mathcal A)$ is a functional Büchi transducer. Here the tile words are nonempty and $\mathcal A$ is a Büchi automaton on the index alphabet $\{1,\dots,m\}$. The transducer has a continuity point relative to its domain if and only if some $i_1i_2\cdots\in L(\mathcal A)$ satisfies $u_{i_1}u_{i_2}\cdots=v_{i_1}v_{i_2}\cdots$.

## Depends on

- [Analytical hierarchy and injective reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [The infinite PCP in a regular ω-language](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md)

## Proof depends on

- [Büchi acceptance condition](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof sketch

Use two new input letters $a,b$. On the domain, deleting the markers $a,b$ leaves an index word in $L(\mathcal A)$, and deleting the indices leaves an infinite marker word. If the marker word contains infinitely many $a$'s, output the $u$-concatenation of the indices. Otherwise output the $v$-concatenation. The two marker conditions are disjoint and ω-regular. Combine the index automaton, the marker condition and the corresponding tile outputs into a Büchi transducer; the infinite index word and nonempty tiles ensure infinite output. At the end of the proof of Theorem 4.6, Finkel chooses the transformation $\psi$ on instance codes to be computable and injective.

For any input in the domain, keep its index positions and letters fixed. After any finite prefix, its marker sequence can be completed either with infinitely many $a$'s or with only finitely many. If the concatenations differ, switching to the opposite marker condition after successively longer prefixes gives inputs approaching the chosen input whose outputs are the other, fixed concatenation. Hence continuity forces equality of the concatenations. Conversely, for an index word with equal concatenations, interleave infinitely many markers with it. Any finite prefix of the common output is already determined in both branches by sufficiently many initial indices. Matching the input up through those indices therefore guarantees that output prefix throughout the domain. This input is a continuity point.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7), 1481–1497 (2012), [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). The infinite correspondence problem is the one in Section 3; the construction and both directions are in the end of the proof of Theorem 4.6 in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1).
