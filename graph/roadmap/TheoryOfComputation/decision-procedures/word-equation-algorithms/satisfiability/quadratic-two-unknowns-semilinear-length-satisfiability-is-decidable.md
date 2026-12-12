# Quadratic word equations in at most two unknowns with semilinear length constraints are decidable

Semilinear length satisfiability is decidable for a single quadratic word equation with at most two distinct unknowns.

More precisely, let $A$ be a nonempty finite alphabet and let $U=V$ be a word equation whose distinct unknowns are $X_1,\ldots,X_d$, where $0\le d\le2$. Assume that every unknown occurs at most twice across $U$ and $V$ together. Given a semilinear set $S\subseteq\mathbb N^d$ as a finite union of linear sets, an algorithm decides whether there is a substitution $h$ with

$$
h(U)=h(V)\qquad\text{and}\qquad (|h(X_1)|,\ldots,|h(X_d)|)\in S.
$$

Constants may occur arbitrarily often, and substitutions may map unknowns to the empty word. The statement concerns one equation and imposes no regular-language constraints on the substituted words. It makes no claim for more than two unknowns and asserts no complexity bound.

## Depends on

- [Semilinear length satisfiability for a word equation](semilinear-length-satisfiability.md)
- [Quadratic, regular and regular-ordered word equations](../../word-equations-with-length/restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Expansion

The published abstract says that the proof recasts the problem as halfspace reachability in the matrix semigroup $\mathrm{SA}(n,\mathbb N)$. No stronger matrix-reachability or complexity claim is part of the statement above.

## Sources

- Joel D. Day and Matthew Konefal, ["Word Equations with Length Constraints via Weak Arithmetics and Matrix Reachability Problems"](https://doi.org/10.1007/978-3-032-09524-4_4), in *Reachability Problems (RP 2025)*, LNCS 16230, pp. 51–67, Springer, 2026, published abstract (decidability for quadratic word equations in at most two unknowns with a semilinear set of solution lengths, and the halfspace-reachability recasting).
