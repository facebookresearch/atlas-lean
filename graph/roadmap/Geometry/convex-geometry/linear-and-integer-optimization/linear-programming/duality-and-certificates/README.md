# Duality and certificates

Pages here give weak and strong duality for linear programs, complementary slackness, rational witnesses, and Farkas-type criteria for when a system of linear equations or inequalities has a nonnegative solution.

- [Weak duality for linear programs](weak-linear-programming-duality.md)
- [Strong linear programming duality](strong-linear-programming-duality.md)
- [Linear programming duality over finite index types](linear-programming-duality-over-finite-index-typ/README.md)
- [Exists nonneg mul Vec eq iff](exists-nonneg-mul-vec-eq-iff.md)
- [Exists nonneg mul Vec le iff](exists-nonneg-mul-vec-le-iff.md)
- [Rational witnesses for linear programs](rational-witnesses-for-linear-programs/README.md)
- [Linear programming](exists-checks-lpgap-zero.md)
- [Complementary slackness for the inequality-form linear program](complementary-slackness-for-the-inequality-form/README.md)
- [Improving rays when one linear program is infeasible](improving-rays-from-lp-infeasibility.md)
- [Feasibility outcomes for a primal and dual linear program](feasibility-outcomes-for-a-primal-dual-pair.md)

## Complementary slackness

For feasible $x,y$ in the [inequality-form pair](feasibility-outcomes-for-a-primal-dual-pair.md), the [duality gap](complementary-slackness-for-the-inequality-form/duality-gap-eq-slack-products.md) is

$$
b^{\mathsf T}y-c^{\mathsf T}x=y^{\mathsf T}(b-Ax)+x^{\mathsf T}(A^{\mathsf T}y-c).
$$

The [complementary slackness criterion](complementary-slackness-for-the-inequality-form/objectives-eq-iff-complementary-slacknes.md) says the objectives agree exactly when $y_i(b-Ax)_i=0$ for every row $i$ and $x_j(A^{\mathsf T}y-c)_j=0$ for every column $j$. The general [weak duality inequality](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-le-primal-value.md) uses a minimization primal.

## Sources

- S. Boyd and L. Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, seventh printing with corrections, 2009, §5.5.2, pp. 242–243, equation (5.48), for the vanishing products at optimality under strong duality.
