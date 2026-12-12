# Array folds logic with an ∃\*∀\* quantifier prefix is undecidable

Adding a universally quantified index to [array folds logic](array-folds-logic-formulas.md), that is allowing formulas with an $\exists^*\forall^*$ prefix, makes its satisfiability undecidable.

**Theorem.** There is no algorithm that decides satisfiability for array folds logic formulas with a block of existential integer quantifiers followed by a block of universal integer quantifiers. Integers range over $\mathbb{Z}$, arrays are finite sequences of integers, and free variables, including array variables, are assigned existentially when testing satisfiability. Undecidability already holds with one universally quantified integer variable.

The cited source reports [PSPACE-completeness for its quantifier-free fragment](array-folds-logic-satisfiability-is-pspace-complete.md); the finite-array boundary semantics remain to be specified. The source also shows that adding a concatenation operator on arrays makes AFL undecidable, by reduction from a theory of concatenation; that extension is not stated here.

## Depends on

- [Array folds logic formulas and satisfiability](array-folds-logic-formulas.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Array folds with one universal index define multiplication](array-folds-define-multiplication.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Proof

Reduce from Hilbert's tenth problem over the nonnegative integers. The Davis–Putnam–Robinson–Matiyasevich theorem applied to a recursively enumerable undecidable halting set gives a polynomial whose natural-number solvability after specializing its input parameter is equivalent to membership in that set.

Given a polynomial equation, move the terms with negative coefficients to the other side. Introduce existential integer variables for the original unknowns and the intermediate values of the two resulting expressions, and constrain all these variables to be nonnegative. Constants, addition, and equality of the final values are directly expressible. For every intermediate product $x=y\cdot z$, use the multiplication encoding with a fresh existentially assigned array. Once the existential assignments are fixed, the conjunction of the universal checks is equivalent to a single universal check with the same integer index in every conjunct. Thus the translation stays in the required prefix and is satisfiable exactly when the polynomial equation has a nonnegative integer solution.

## Remarks

The proof of Theorem 4.2 in the cited version uses windows from $j$ through $j+y$, truncated at the array boundary. Those conditions do not by themselves encode the product: for the array $(0,0,1)$ and $y=2$, each tested window contains one $1$, yet the length is $3$, not $2\cdot 1$. The linked multiplication lemma instead tests full windows of length $y$ and fixes the positions of the first and last block ends. For satisfiability without universal quantifiers, Theorem 4.1 of the source reports PSPACE-completeness, with the boundary semantics open as said above.

## Sources

- Przemysław Daca, Thomas A. Henzinger, and Andrey Kupriyanov, *Array Folds Logic*, CAV 2016, [doi:10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13). In [arXiv:1603.06850v3](https://arxiv.org/html/1603.06850v3), see §4.1, Theorem 4.2 and its proof, and §4, Theorem 4.1 for quantifier-free satisfiability.
