# Regular word equations with regular constraints are PSPACE-complete

With regular constraints given by explicit nondeterministic finite automata, satisfiability of regular word equations is PSPACE-complete.

Let the input be a word equation $\alpha = \beta$, with $\alpha$ and $\beta$ nonempty words over an alphabet of constants $A$ and a set of variables, together with, for each variable $x$ of the equation, a regular constraint $L_x \subseteq A^*$ given by an explicitly listed nondeterministic finite automaton. The alphabet $A$ is part of the input. The question is whether some solution $h$ of $\alpha = \beta$ (a substitution of possibly empty words over $A$ for the variables, fixing every constant) satisfies $h(x) \in L_x$ for every variable $x$. The size of the input is the length of its encoding, including all states and transitions of the automata.

Restricted to [regular](restricted-classes-of-word-equations.md) equations, those in which every variable occurs at most once on each side, this problem is PSPACE-complete.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Nielsen transformations decide quadratic word equations](nielsen-transformations-solve-quadratic-equations.md)
- [Regular-ordered equations with regular constraints are PSPACE-complete](regular-ordered-with-regular-constraints-pspace-complete.md)

## Expansion

Membership is part of Theorem 7 of Manea, Nowotka and Schmid, which states that the problem is PSPACE-complete. Their proof of the theorem gives the hardness; for membership they remark that regular constraints can be easily incorporated into algorithms for the general solvability problem, which they cite as being in PSPACE (Plandowski; Jeż). The page on Nielsen transformations for quadratic equations is listed for a second route to membership: its third statement puts quadratic equations with regular constraints in PSPACE, and regular equations are quadratic. That is not the argument of Manea, Nowotka and Schmid, and the sources of that statement are marked there as not read, so the membership stated here rests on their Theorem 7. Hardness: the hard equations $x_1 \# x_2 \# \cdots \# x_{m-1} = x_2 \# x_3 \# \cdots \# x_m$ of the page on regular-ordered equations are regular. This is the reduction by which Manea, Nowotka and Schmid prove the hardness, from intersection emptiness for nondeterministic finite automata.

## Sources

- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Solvability Problem for Restricted Classes of Word Equations", Developments in Language Theory (DLT 2016), LNCS 9840, pp. 306–318, 2016, <https://doi.org/10.1007/978-3-662-53132-7_25>; read as the author preprint <http://www.mlschmid.de/preprints/conferences/2016_DLT_preprint.pdf>: Section 1 (the general solvability problem is in PSPACE, citing Plandowski and Jeż), Section 2 (word equations with nonempty sides, regular equations, regular constraints given as NFAs) and Section 4, the paragraph before Theorem 7 (regular constraints can be easily incorporated into algorithms for the general solvability problem), Theorem 7 ("Solving word equations with regular constraints is PSPACE-complete, even for regular equations") and its proof, p. 7 of the preprint.
- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>: Section 4, the paragraph before Proposition 19 (PSPACE-completeness for regular equations, credited to Manea, Nowotka and Schmid), p. 18:11.
