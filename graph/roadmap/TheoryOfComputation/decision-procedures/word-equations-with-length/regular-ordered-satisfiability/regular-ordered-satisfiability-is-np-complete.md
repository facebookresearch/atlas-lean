# Regular-ordered word equations are NP-complete

Deciding whether a regular-ordered word equation has a solution is NP-complete. Hardness holds already when both sides have the same variables in the same order; the upper bound also allows variables occurring on only one side.

The input comprises a finite alphabet of constants and a regular-ordered equation with two nonempty sides. Substitutions fix the constants and can map variables to the empty word. The satisfiability problem under these conventions is NP-complete, and remains NP-complete on strictly regular-ordered equations. The upper bound comes from the strict bound on each variable image in a shortest solution. The lower bound uses a reduction from unary 3-PARTITION through programmed rewriting and overlapping solutions.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Regular-ordered word equation satisfiability belongs to NP](regular-ordered-satisfiability-belongs-to-np.md)
- [Regular-ordered word equation satisfiability is NP-hard](regular-ordered-satisfiability-is-np-hard.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Abstract, Section 1, Theorems 4 and 18, and Section 6. The syntactic restriction to identical variable lists is polynomial-time checkable and preserves the NP upper bound.
