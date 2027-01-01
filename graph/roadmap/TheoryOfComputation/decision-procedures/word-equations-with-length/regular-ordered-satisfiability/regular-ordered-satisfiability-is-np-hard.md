# Regular-ordered word equation satisfiability is NP-hard

Satisfiability of regular-ordered word equations is NP-hard even on equations in which both sides contain exactly the same variables in the same order.

The input equation has two nonempty sides over a finite alphabet of constants and a disjoint set of variables. Each variable occurs once per side in the same order on both sides. Solutions fix the constants and can map variables to the empty word. Even with these restrictions, every decision problem in NP reduces to satisfiability by a polynomial-time many-one reduction; the unrestricted regular-ordered case is consequently NP-hard as well.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Programmed rewriting is NP-complete](programmed-rewriting-is-np-complete.md)
- [Overlapping solutions characterize programmed rewriting](overlapping-solutions-characterize-programmed-rewriting.md)
- [Separators force overlapping solutions](separators-force-overlapping-solutions.md)
- [NP-hardness transfers along reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Proof outline

For a programmed rewriting instance, first use its equation with a fresh marker, whose overlapping solutions characterize positive instances. Then insert the separator blocks to turn the existence of an overlapping solution into ordinary satisfiability. The final equation has the same variables in the same order on each side. The construction copies the input words and adds only a constant number of symbols per rule and endpoint. Numbering variables by binary indices still gives a polynomial-time construction under an explicit bitstring encoding. Malformed source inputs can be sent to the fixed unsatisfiable equation $a=b$ over two different constants. The hard rewriting instances use $a,b,c$, and this construction adds only $\#$, so this family of equations uses just four constants. No assertion is made for every fixed smaller alphabet.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Abstract and Section 1 (same variables on both sides), Theorem 4 and Lemmas 7, 9 and 11, pp. 18:5–18:8.
