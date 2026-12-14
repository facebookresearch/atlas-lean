# Löwenheim–Behmann decidability of the monadic class

Satisfiability of first-order sentences over vocabularies with only unary relation symbols, with or without equality, is decidable and NEXPTIME-complete, and satisfiable sentences have models of exponential size.

**Theorem (Löwenheim, 1915; Lewis, 1980).** Let $\varphi$ be a first-order sentence over a vocabulary consisting of $k \ge 0$ unary relation symbols, possibly with equality, without nullary symbols or truth constants, evaluated in structures with nonempty domain, and let $q$ be its quantifier rank. If $\varphi$ is satisfiable then it has a model with at most $2^k \cdot \max(1, q)$ elements. Consequently satisfiability for the monadic class, with or without equality, is decidable. It is $\mathrm{NEXPTIME}$-complete: Lewis proved this for the class without identity, and the upper bound with equality follows from the size bound by guessing a model of at most $2^k \max(1, q)$ elements and evaluating $\varphi$ on it in time $2^{O(|\varphi|^2)}$.

## Expansion

Elements of a model realizing the same of the $2^k$ unary atomic types are interchangeable. Two structures in which, for each type, the type classes either have the same size or both have at least $q$ elements satisfy the same sentences of quantifier rank at most $q$, with or without equality: Duplicator wins the $q$-round Ehrenfeucht–Fraïssé game by answering inside the corresponding type class, using equality-respecting choices, since at most $q$ elements of a class are ever pebbled. Hence every class can be shrunk to at most $\max(1, q)$ elements without changing the truth of $\varphi$, and nonempty classes stay nonempty. Hardness (Lewis) encodes exponential tiling problems with unary predicates naming coordinate bits.

Key unstated prerequisites needed before this node is ready for formalization:

- Unary atomic types and type-class cardinalities
- Ehrenfeucht–Fraïssé games with equality for counting up to the quantifier rank
- Nondeterministic exponential-time evaluation of a sentence on a guessed model

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Sources

- H. R. Lewis, "Complexity results for classes of quantificational formulas", Journal of Computer and System Sciences 21(3) (1980), 317–353, [doi:10.1016/0022-0000(80)90027-6](https://doi.org/10.1016/0022-0000%2880%2990027-6) (NEXPTIME-completeness of the monadic class without identity).
- L. Löwenheim, "Über Möglichkeiten im Relativkalkül", Mathematische Annalen 76 (1915), 447–470, [doi:10.1007/BF01458217](https://doi.org/10.1007/BF01458217) (decidability of the monadic class).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer (1997), [doi:10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2) (Chapter 6, the monadic class with equality and its small model property).
