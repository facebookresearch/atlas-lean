# Feasibility outcomes for a primal and dual linear program

Let $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and $c\in\mathbb R^n$. Write

$$
P=\{x\in\mathbb R^n:x\ge 0,\ Ax\le b\},\qquad
D=\{y\in\mathbb R^m:y\ge 0,\ A^{\mathsf T}y\ge c\},
$$

with componentwise inequalities. Consider the primal maximization of $c^{\mathsf T}x$ over $P$ and the dual minimization of $b^{\mathsf T}y$ over $D$. Exactly one of the following occurs:

1. Both are feasible. The maximum and minimum are attained and equal.
2. Only the primal is feasible. Its objective is unbounded above.
3. Only the dual is feasible. Its objective is unbounded below.
4. Neither is feasible.

Unboundedness refers to objective values, not to the size of the feasible region. In particular an unbounded objective on either side rules out feasibility on the other. Simultaneous infeasibility can occur.

## Depends on

- [Feasible region of a linear program](../feasible.md): use $(A,b)$ for the primal and $(-A^{\mathsf T},-c)$ for the dual.

## Proof depends on

- [Weak duality for linear programs](weak-linear-programming-duality.md): a feasible point on either side bounds the opposite objective.
- [Strong linear programming duality](strong-linear-programming-duality.md): when both sides are feasible, obtain a feasible pair of equal value.
- [Linear-programming optimality certificate](../../feasible-pair-equal-objectives-optimal.md): certify that the equal values are attained optima.
- [Improving rays when one linear program is infeasible](improving-rays-from-lp-infeasibility.md): use the negative or positive slope in the two cases with only one feasible side.

## Sources

- D. P. Williamson, [*Mathematical Programming I, Lecture 7*](https://people.orie.cornell.edu/dpw/orie6300/fall2008/Lectures/lec07.pdf), Cornell ORIE 6300, September 23, 2008, notes by Gabriel Zayas-Caban, Theorem 3, pp. 7-3–7-4, with $-x\le 0$ included in the primal constraints and the corresponding dual slack eliminated.
- S. Boyd and L. Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, seventh printing with corrections, 2009, §5.2.4, p. 227, paragraph on linear programs (including the possibility of two infeasible problems).
- A. Schrijver, [*A Course in Combinatorial Optimization*](https://homepages.cwi.nl/~lex/files/dict.pdf), CWI and University of Amsterdam, March 23, 2017, §2.4, Theorem 2.6, pp. 34–35, and Corollary 2.6a, pp. 36–37, for the free-variable and equality forms of duality, respectively.
