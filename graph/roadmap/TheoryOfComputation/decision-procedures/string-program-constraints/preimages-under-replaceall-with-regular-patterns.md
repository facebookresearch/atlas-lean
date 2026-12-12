# Pre-images of regular constraints under replaceAll with regular patterns

Satisfiability of a straight-line replaceAll constraint with regular patterns is reduced to nonemptiness of intersections of regular languages by removing the replaceAll terms one at a time, each removal replacing the regular constraints on the result of a term by regular constraints on its subject and on its replacement.

This node covers that removal step for a pattern that is a regular expression, its iteration along the [dependency graph](straight-line-replaceall-constraints.md) of a formula, and the space used by the resulting procedure.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [Replacement automaton for a regular pattern](regular-pattern-replacement-automaton.md)

## Proof depends on

- [Satisfiability of a single-letter replaceAll constraint by guessed state pairs](satisfiability-of-single-letter-replaceall-by-guessed-state-pairs.md)

## Expansion

This node still needs its proof broken down. What the source supplies, and what it leaves to the expansion:

- **One step, single-letter pattern.** Proposition 6.1, now its own page, linked above.
- **Many steps, single-letter pattern (Section 6.2, Appendix B).** The source picks a variable $x$ with no predecessor in the dependency graph and two outgoing edges $(x, (l, a), y)$ and $(x, (r, a), z)$; for each constraint $(T, P)$ collected on $x$ (a transition graph $T$ with a set $P$ of pairs of its states, standing for the automata $T$ with initial state $q$ and final state $q'$ for $(q, q') \in P$) it guesses a set $T_{j,z}$ of state pairs, adds $(T_j, T_{j,z})$ to the constraints on $z$ and $(T_{T_j,a,T_{j,z}}, P_j)$ to those on $y$, and deletes the two edges; at the end it tests, for each source variable, the nonemptiness of the intersection of its collected constraints. Its correctness is Proposition B.1, "$C_i$ is satisfiable iff there are sets $T_{j,z}$ such that $C_{i+1}$ is satisfiable", argued by "an argument similar to that of Proposition 6.1".
- **One step, regular pattern (Section 8).** For $L(e_0) = \{\varepsilon\}$ the source gives a procedure: guess $T_z \subseteq Q_1 \times Q_1$, add an $\varepsilon$-transition $(q, \varepsilon, q')$ to $A_1$ for each $(q, q') \in T_z$ and remove the $\varepsilon$-transitions, and test the nonemptiness of $L(A_2) \cap L(B_{A_1,\varepsilon,T_z})$ and of $L(A_3) \cap \bigcap_{(q,q') \in T_z} L(A_1(q, q'))$, without proof. For $\varepsilon \notin L(e_0)$ it constructs the [parsing automaton](leftmost-longest-parsing-automaton.md) and the [replacement automaton](regular-pattern-replacement-automaton.md), states the criterion only by analogy with Section 7, and states without proof that the parsing automaton has a unique accepting run of the stated shape and has $2^{O(p(|A_0|))}$ states. For $\varepsilon \in L(e_0)$ together with nonempty words it gives no construction: "can be dealt with in a slightly more technical albeit similar way" (p. 3:20). An expansion has to state the criterion for each of the three kinds of pattern, prove the parsing property of the automaton, and supply the construction for the third kind.
- **Many steps, regular pattern.** The source says only that the edges are removed "in a top-down manner" as in the single-letter case (p. 3:24); an expansion has to state and prove the step lemma on formulas with several replaceAll terms, with the dependency graph's edge labels $(l, e)$ and $(r, e)$.
- **Space (Section 8, Appendix E).** Each removal along an l-edge multiplies the state space of a collected constraint by $2^{O(p(|e|))}$ and the collected constraints are exponentially many; the source concludes that exponential space suffices for the final intersection tests. The path count behind the number of constraints is Proposition 4.5 and Proposition 6.4, which belong to [the PSPACE fragments](pspace-fragments-of-straight-line-replaceall.md).
- **Constant patterns (Section 7).** Window profiles (Definition 7.1, at most $|u|$ of them by Proposition 7.2) and the parsing automaton $\mathcal{A}_u$ (Definition 7.4) are the special case of a constant word $u$; a constant word is a regular expression, so the case is covered by the regular-expression case, and an expansion may use it as a stepping stone.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 5, Sections 6.2 and 6.2.1 (Proposition 6.4), Section 7 (Definitions 7.1 and 7.4, Proposition 7.2), Section 8, and Appendices B, D and E.
