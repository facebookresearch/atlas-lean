# Scaling products of sets

Let a group $G$ act on each set $X_i$ in a family indexed by $I$. Fix $S\subseteq I$, subsets $T_i\subseteq X_i$, and $g\in G$. The image under $g$ of all tuples $x\in\prod_i X_i$ satisfying $x_i\in T_i$ for $i\in S$ is exactly the set of tuples $y$ with $y_i\in gT_i$ for $i\in S$. Coordinates outside $S$ are unrestricted on both sides.

## Idea

The allowed coordinates can be tested one at a time. To recover a tuple before the translation, apply the inverse group element in every coordinate, including the unconstrained ones.

Source: Mathlib, [`smul_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/PointwisePi.lean#L41 "smul_pi").

## Statements

- [Translation of an indexed product with coordinate constraints](product-translation.md)
