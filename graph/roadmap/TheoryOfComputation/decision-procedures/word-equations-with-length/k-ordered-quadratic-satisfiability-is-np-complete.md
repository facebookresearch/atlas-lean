# Satisfiability of k-ordered quadratic word equations is NP-complete

For every fixed $k \ge 1$, deciding whether a given $k$-ordered quadratic word equation has a solution is NP-complete.

The input is the explicitly written equation $\alpha=\beta$ over variables and terminal symbols; $k$ is fixed outside the input, variables may be mapped to the empty word, and no length constraints or regular constraints are present. The NP-hard instances used by the cited reduction have nonempty sides and use the four terminal symbols $a,b,c,\#$.

## Depends on

- [$k$-ordered quadratic word equations](k-ordered-quadratic-word-equations.md)
- [NP-complete decision problems](../../complexity-classes/mahaney-s-theorem/npcomplete.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Satisfiability of k-ordered quadratic word equations is in NP](k-ordered-quadratic-satisfiability-is-in-np.md)
- [Regular-ordered word equations are NP-complete](regular-ordered-equations-are-np-complete.md)

## Expansion

Membership in NP is the preceding page.

For hardness, Day, Manea and Nowotka reduce the strongly NP-complete problem 3-PARTITION to REWRITING WITH PROGRAMMED RULES and then reduce that problem to satisfiability of regular-ordered equations. The equations produced by the second reduction contain exactly the same variables, each once on each side and in the same order. Cutting both sides just after each variable, with the final pair of blocks also containing the trailing constants, gives one pair of blocks per variable. Each pair uses only that variable and constants, so every hard instance is $1$-ordered. Every $1$-ordered equation is $k$-ordered for $k \ge 1$, and the same polynomial-time construction is therefore a reduction to the problem on this page.

In the first reduction, the programmed-rewriting words use $a,b,c$; the second adds the separator $\#$. This proves the stated uniform NP-hardness result and identifies a four-symbol hard subfamily, but does not claim NP-hardness for every separately fixed alphabet with at least two symbols.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Introduction, "Our Contribution" (the $k$-ordered class generalizes regular-ordered equations and inherits their NP-hardness), Definition 18, and Proposition 19 (membership in NP for fixed $k$).
- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Abstract and Section 1 (hardness with the same variables in the same order on both sides), Problem 3 and Lemma 7 (the strongly NP-complete source problem and REWRITING WITH PROGRAMMED RULES), Theorem 4 with Definition 8 and Lemmas 9–11 (the reduction to regular-ordered equations), and Theorem 18 (membership in NP). The explicit equations and the $a,b,c,\#$ alphabet are written in the appendix of the extended version, arXiv:1702.07922v2, proofs of Lemmas 4 and 6.
