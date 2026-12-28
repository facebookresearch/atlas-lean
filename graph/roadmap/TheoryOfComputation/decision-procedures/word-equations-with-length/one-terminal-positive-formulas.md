# Positive one-terminal formulas with length constraints

A positive one-terminal formula combines, by conjunction and disjunction, word equations in which no constant other than one fixed letter occurs; together with a system of linear length constraints it defines a satisfiability problem.

Let $A$ be a finite alphabet of constants with at least two letters, $a \in A$ one fixed letter, and $X$ a set of variables disjoint from $A$. A *one-terminal word equation* is a word equation $U = V$ with $U, V \in (X \cup \{a\})^*$: no constant other than $a$ occurs in it, although $A$ may contain further letters. A *positive one-terminal formula* is built from one-terminal word equations by conjunction $\wedge$ and disjunction $\vee$ alone, with no negation and no quantifiers. A *system of linear length constraints* $\theta$ is a finite set of linear equations

$$c_0 + \sum_{x \in X} c_x |x| = 0$$

with integer coefficients $c_0$ and $c_x$, only finitely many of them nonzero, in the lengths $|x|$ of the variables.

A *solution* of a positive one-terminal formula $\varphi$ with the length constraints $\theta$ is a substitution $h : X \to A^*$, extended to $(A \cup X)^*$ as the morphism fixing every constant, such that $\varphi$ is true when each of its equations $U = V$ is read as $h(U) = h(V)$ and $\wedge$ and $\vee$ are read as usual, and every equation of $\theta$ holds when each $|x|$ is read as the length $|h(x)|$. Variables may be mapped to the empty word, and the words $h(x)$ may contain letters of $A$ other than $a$.

For fixed $A$ and $a$, the *satisfiability problem for positive one-terminal formulas with length constraints* takes as input a positive one-terminal formula $\varphi$ together with a system $\theta$ of linear length constraints, the integers of $\theta$ written in binary, and asks whether $\varphi$ with $\theta$ has a solution in $A^*$.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Sources

- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Section 2 (linear length constraints as systems of linear Diophantine equations) and Proposition 4 (the one-terminal positive fragment with length constraints).
- Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Extended Word Equations: The Boundary Between Decidability and Undecidability", arXiv:1802.00523v1, 2018 (extended version), Section 2 (alphabets with at least two letters unless stated otherwise, substitutions as morphisms fixing the constants, a system $\theta$ of linear Diophantine equations in the lengths of the variables) and Theorem 5.1 (quantifier-free positive formulae over word equations $U = V$ with $U, V \in (X \cup \{a\})^*$, with linear length constraints).
- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2 (solutions as morphisms fixing the letters), Definition 1 (quantifier-free formulas built from word equations by $\wedge$, $\vee$ and $\neg$, and their semantics) and Definition 3 (linear length equalities $c_0 + \sum_i c_i |x_i| = 0$ with integer coefficients, $|x|$ ranging over the natural numbers).
