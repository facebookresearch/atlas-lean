# Ackermann's decidable prefix class with one universal quantifier

Satisfiability is decidable for relational first-order sentences with prefix of existential quantifiers, one universal quantifier and existential quantifiers, with or without equality, and the class has the finite model property; without equality it is EXPTIME-complete.

**Theorem (Ackermann, 1928; Lewis, 1980).** The Ackermann class consists of the sentences $\varphi = \exists x_1 \cdots \exists x_m \, \forall y \, \exists z_1 \cdots \exists z_n \, \psi$ over a finite relational vocabulary without constants or function symbols, with $\psi$ quantifier-free. (i) Without equality, a sentence of the Ackermann class is satisfiable if and only if it has a finite model (Ackermann), and the set of satisfiable sentences of the class is complete for deterministic exponential time under polynomial-time reductions (Lewis, whose analysis excludes function signs and identity). (ii) With equality allowed in $\psi$, the class still has the finite model property, so its satisfiability problem is decidable (see Börger, Grädel and Gurevich).

## Expansion

After Skolemizing, the inner existential quantifiers become unary functions of the single universal variable and the outer ones constants. Ackermann's argument, as presented by Börger, Grädel and Gurevich, builds a finite model from an arbitrary one by keeping finitely many copies of the realized one-element types over the constants and choosing the values of the unary Skolem functions among these copies, which is possible because each instance of the matrix involves only one value of the universal variable together with its Skolem images; with equality the construction keeps enough copies of each type that the equalities required by the matrix can be met. Lewis's exponential-time upper bound for the equality-free class comes from an alternating polynomial-space procedure on such type descriptions, and his lower bound encodes alternating linear-space machines already with monadic predicates; the equality case is not covered by Lewis's complexity analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- Skolemization of the inner existential quantifiers into unary functions
- Finite models assembled from copies of realized types, with and without equality
- Alternating polynomial space equals deterministic exponential time

## Depends on

None.

## Proof depends on

- [Skolemization preserves satisfiability](../skolemization-preserves-satisfiability.md)

## Sources

- W. Ackermann, "Über die Erfüllbarkeit gewisser Zählausdrücke", Mathematische Annalen 100 (1928), 638–649, [doi:10.1007/BF01448869](https://doi.org/10.1007/BF01448869) (finite model property and decidability without equality).
- H. R. Lewis, "Complexity results for classes of quantificational formulas", Journal of Computer and System Sciences 21(3) (1980), 317–353, [doi:10.1016/0022-0000(80)90027-6](https://doi.org/10.1016/0022-0000%2880%2990027-6) (Sections 1 and 2A, the equality-free setting, and the exponential-time completeness of the Ackermann class).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer (1997), [doi:10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2) (Chapter 6, the classical solvable cases, including the Ackermann class with equality).
