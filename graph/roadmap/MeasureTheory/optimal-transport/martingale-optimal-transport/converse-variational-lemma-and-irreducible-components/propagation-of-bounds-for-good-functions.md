# Propagation of bounds for good functions

Let $c$ be a continuous cost function and $G$ a finite set.

1. Let $G = \{(x_i, y_i^-), (x_i, y_i^+) : i = 1, 2\}$ with $y_i^- < x_i < y_i^+$ and $]y_1^-, y_1^+[\, \cap\, ]y_2^-, y_2^+[\, \ne \emptyset$. For bounded intervals $K_1^\pm$ there are bounded intervals $K_2^\pm$ such that every $G$-good $\psi$ with $\psi(y_1^\pm) \in K_1^\pm$ has $\psi(y_2^\pm) \in K_2^\pm$.
2. Let $G = \{(x_1, y_1^-), (x_1, y_1^+), (x_2, y_2)\}$ with $y_1^- < x_1 < y_1^+$ and $y_2 \in\, ]y_1^-, y_1^+[$. For bounded intervals $K_1^\pm$ there is a bounded interval $K_2$ such that every $G$-good $\psi$ with $\psi(y_1^\pm) \in K_1^\pm$ has $\psi(y_2) \in K_2$.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof

Let $\psi$ be $G$-good with affine functions $a_x$, and $\psi(y_1^\pm) \in K_1^\pm$.

*Lower bounds on $-\psi$.* $a_{x_1}$ takes the values $-\psi(y_1^\pm) + c(x_1, y_1^\pm)$, which lie in bounded sets, at the two points $y_1^- < y_1^+$, so its values at any fixed point lie in a bounded set. Since $-\psi(y) \ge a_{x_1}(y) - c(x_1, y)$ for $y \in Y_G$, we get $-\psi(y) \ge q$ at the remaining points $y = y_2^\pm$ (resp. $y_2$), for a constant $q$ depending only on the data.

*Upper bounds on $-\psi$ in part 1.* Let $L = a_{x_2}$, so $L(y_2^\pm) = -\psi(y_2^\pm) + c(x_2, y_2^\pm) \ge m$ with $m = q + \min_\pm c(x_2, y_2^\pm)$, and $L(y_1^\pm) \le -\psi(y_1^\pm) + c(x_2, y_1^\pm) \le M$ for a constant $M$. If one of $y_1^\pm$, say $z$, lies in $]y_2^-, y_2^+[$, write $z = t y_2^- + (1 - t) y_2^+$ with $t \in\, ]0, 1[$; then $t L(y_2^-) + (1 - t) L(y_2^+) = L(z) \le M$ and both values are $\ge m$, so $L(y_2^-) \le (M - (1 - t) m)/t$ and $L(y_2^+) \le (M - t m)/(1 - t)$. Otherwise the overlap of the two open intervals forces $y_1^- \le y_2^-$ and $y_2^+ \le y_1^+$, so $y_2^\pm$ are convex combinations of $y_1^\pm$ and $L(y_2^\pm) \le M$. In both cases $-\psi(y_2^\pm) = L(y_2^\pm) - c(x_2, y_2^\pm)$ is bounded above.

*Upper bound in part 2.* $a_{x_2}(y_2) = -\psi(y_2) + c(x_2, y_2)$, and $y_2$ is a convex combination of $y_1^\pm$, where $a_{x_2}(y_1^\pm) \le -\psi(y_1^\pm) + c(x_2, y_1^\pm)$ is bounded above; so $-\psi(y_2)$ is bounded above.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.2, Lemma A.13 and its proof. The argument above covers every ordering of the points.
