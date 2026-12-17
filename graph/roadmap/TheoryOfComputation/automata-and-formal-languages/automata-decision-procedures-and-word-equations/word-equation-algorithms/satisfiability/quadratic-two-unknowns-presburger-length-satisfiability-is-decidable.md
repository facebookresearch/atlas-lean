# Quadratic word equations in at most two unknowns with Presburger length constraints are decidable

For a single quadratic word equation with at most two distinct unknowns, satisfiability with a Presburger formula constraining the unknowns' lengths is decidable.

Let $A$ be a nonempty finite alphabet, let $U=V$ have distinct unknowns $X_1,\ldots,X_d$ with $0\le d\le2$, and assume that every unknown occurs at most twice across both sides. Given a formula $\varphi(n_1,\ldots,n_d)$ of first-order Presburger arithmetic over $\mathbb N$, an algorithm decides whether there is a substitution $h$ such that

$$
h(U)=h(V)\qquad\text{and}\qquad \mathbb N\models\varphi(|h(X_1)|,\ldots,|h(X_d)|).
$$

The formula may contain auxiliary first-order quantifiers. This is only a decidability statement: it gives no bound on the cost of converting the formula to a semilinear presentation and no complexity bound for the resulting decision procedure. It adds no regular-language constraints on the substituted words.

## Depends on

- [Word equations with length and regular constraints](../../word-equations-with-length/part-01/length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](../../word-equations-with-length/part-01/restricted-classes-of-word-equations.md)

## Proof depends on

- [Quadratic word equations in at most two unknowns with semilinear length constraints are decidable](quadratic-two-unknowns-semilinear-length-satisfiability-is-decidable.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)

## Sources

- Joel D. Day and Matthew Konefal, ["Word Equations with Length Constraints via Weak Arithmetics and Matrix Reachability Problems"](https://doi.org/10.1007/978-3-032-09524-4_4), in *Reachability Problems (RP 2025)*, LNCS 16230, pp. 51–67, Springer, 2026, published abstract (decidability for semilinear sets of solution lengths in the quadratic, at-most-two-unknown case).
- Seymour Ginsburg and Edwin H. Spanier, ["Semigroups, Presburger formulas, and languages"](https://doi.org/10.2140/pjm.1966.16.285), *Pacific Journal of Mathematics* 16 (1966), Theorem 1.3, p. 288 (Presburger-definable sets are exactly the semilinear sets, with an effective conversion in both directions).
