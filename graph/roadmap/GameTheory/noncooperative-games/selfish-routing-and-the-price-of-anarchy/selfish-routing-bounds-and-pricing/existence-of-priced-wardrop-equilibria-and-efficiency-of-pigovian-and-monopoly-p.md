# Existence of priced Wardrop equilibria and efficiency of Pigovian and monopoly prices

Consider finitely many parallel links whose latencies $\ell_i$ are continuous and nondecreasing on $[0, \infty)$, users with reservation utility $R$, and a demand $d \ge 0$; a flow $x$ is feasible when $x \ge 0$ and $\sum_i x_i \le d$.

1. For every price vector $p \ge 0$, the [priced Wardrop equilibria](../is-priced-wardrop.md) are exactly the feasible minimizers of the potential $\sum_i \int_0^{x_i} (\ell_i + p_i) - R \sum_i x_i$ over the feasible flows, and one exists.
2. If every $\ell_i$ is differentiable at every point of $[0, \infty)$, then at every social optimum $x$, a feasible flow maximizing the [social surplus](../priced-social-surplus.md) $\sum_i x_i (R - \ell_i(x_i))$, the marginal-cost (Pigovian) prices $p_i = x_i \ell_i'(x_i)$ make $x$ a priced Wardrop equilibrium.
3. If a single monopolist owning all the links sets prices $p$ with an equilibrium response $x$, and no prices with any equilibrium response give a higher [profit](../priced-provider-profit.md) $\sum_i p_i x_i$, then $x$ is a feasible flow maximizing the social surplus, and the monopolist's profit plus the [consumer surplus](../priced-consumer-surplus.md) equals that maximal social surplus; moreover the consumer surplus is zero, the monopolist charging $R - \ell_i(x_i)$ on every link $i$ with $x_i > 0$.

The source assumes latencies that are moreover convex, zero at zero flow and possibly infinite beyond a capacity; items 2 and 3 need neither convexity nor more than differentiability on $[0, \infty)$.

## Sources

- Asuman Ozdaglar and R. Srikant, "Incentives and Pricing in Communications Networks", Algorithmic Game Theory, Cambridge University Press, 2007.
- Daron Acemoglu and Asuman Ozdaglar, "Competition and Efficiency in Congested Markets", Mathematics of Operations Research 32(1) (2007), 1–31: Section 2, Lemma 2.1, Proposition 2.1 with problem (4), Definition 2.2 with equations (7) and (8), and Section 3, Definition 3.1 and Proposition 3.2, which states the monopoly result as the equality of the flows of monopoly equilibria and the social optima; the Pigovian claim (item 2), from the optimality conditions (7) and the equilibrium conditions (2), and the proof of the part of Proposition 3.2 stated in item 3, which the source omits, are derived here.
