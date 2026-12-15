# Semilinear length satisfiability for a word equation

Let $A$ be a nonempty finite alphabet and let $U=V$ be a single word equation whose distinct unknowns, in a fixed order, are $X_1,\ldots,X_d$. Following the graph's [free-monoid convention for word equations with length constraints](../../word-equations-with-length/length-and-regular-constraints.md), a substitution $h$ fixes every letter of $A$ and assigns a word of $A^*$, possibly empty, to each unknown.

A **semilinear length constraint** is a set $S\subseteq\mathbb N^d$ supplied as a finite union of linear sets. A linear set has a base vector $b\in\mathbb N^d$ and finitely many period vectors $p_1,\ldots,p_k\in\mathbb N^d$, and consists of the vectors

$$
b+\sum_{i=1}^k n_i p_i\qquad(n_1,\ldots,n_k\in\mathbb N).
$$

The pair $(U=V,S)$ is **semilinear-length satisfiable** when there is a substitution $h$ such that

$$
h(U)=h(V)\qquad\text{and}\qquad (|h(X_1)|,\ldots,|h(X_d)|)\in S.
$$

The corresponding decision problem asks, from the written equation and the finite-union presentation of $S$, whether such a substitution exists. The empty union is allowed and represents an unsatisfiable length constraint.

## Depends on

- [Word equations with length and regular constraints](../../word-equations-with-length/length-and-regular-constraints.md)
- [Semilinear set of vectors](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- Joel D. Day and Matthew Konefal, ["Word Equations with Length Constraints via Weak Arithmetics and Matrix Reachability Problems"](https://doi.org/10.1007/978-3-032-09524-4_4), in *Reachability Problems (RP 2025)*, LNCS 16230, pp. 51–67, Springer, 2026, published abstract (the decision problem of asking whether a word equation has a solution whose length vector belongs to a semilinear set).
- Seymour Ginsburg and Edwin H. Spanier, ["Semigroups, Presburger formulas, and languages"](https://doi.org/10.2140/pjm.1966.16.285), *Pacific Journal of Mathematics* 16 (1966), Section 1, pp. 286–288 (linear sets, semilinear sets, and their finite presentations).
