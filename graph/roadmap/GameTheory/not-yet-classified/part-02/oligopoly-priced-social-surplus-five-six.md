# Oligopoly pricing on parallel links achieves at least 5/6 of the optimal surplus

Let
finitely many parallel links carry a demand $d$ of users with reservation utility $R$, link $i$
having a latency $\ell_i$ that is convex, nondecreasing and continuous on $[0, \infty)$ and
differentiable at every point of $[0, \infty)$, with $\ell_i(0) = 0$. Each link $i$ is owned by a
provider $\mathrm{owner}(i)$, which sets per-unit prices on its links. At a pure-strategy oligopoly
equilibrium (`IsOligopolyEquilibrium`), that is, flows $x$ forming a priced Wardrop equilibrium at
prices $p$ (`IsPricedWardrop`) such that no provider earns more at any priced Wardrop equilibrium
after changing the prices of its own links, suppose that each link carrying positive flow with
zero latency is the only link its owner owns. Then the social surplus
$\sum_i x_i (R - \ell_i(x_i))$ (`pricedSocialSurplus`) is at least $5/6$ of that of every flow
$y \ge 0$ with $\sum_i y_i \le d$ (`pricedFeasible`), hence at least $5/6$ of the optimal social
surplus, for any number of links and any ownership.

The bound is tight: for every $n \ge 2$, on $n$ links each owned by a different provider, with
$d = R = 1$ and latencies $\ell_0 = 0$ and $\ell_i(t) = \tfrac32 (n - 1) t$ for $i \ne 0$
(`tightLatency`), which satisfy the assumptions above, the prices $p_0 = 1$ and $p_i = 1/2$
(`tightPrice`) and the flows $x_0 = 2/3$ and $x_i = 1/(3(n - 1))$ (`tightFlow`) form an oligopoly
equilibrium of social surplus $5/6$, while the optimal social surplus is $1$.

The page's smooth latencies are taken here to be differentiable at every flow; their continuity and
monotonicity on $[0, \infty)$ are conditions of `IsPricedWardrop`. The assumption on links of zero
latency is the source's Assumption 4.1.

The source's version: Acemoglu and Ozdaglar state the bound for a reservation utility $R > 0$ and
the demand normalized to $d = 1$, for latencies satisfying their Assumption 2.1 (closed, convex
and nondecreasing, possibly infinite, with $\ell_i(0) = 0$), Assumption 4.1, and Assumption 4.2
(the latencies of some provider real-valued and continuously differentiable), at the pure-strategy
equilibria of the games that have one, comparing with the social optimum. They prove it through
their characterization of equilibrium prices (Proposition 4.4) and finite-dimensional relaxations;
this proof, which derives the needed half of that characterization by explicit deviations and
replaces the relaxations by a per-link quadratic bound, is derived here (see the module notes).
Their Example 5.2 is the tight instance.

## Sources

- D. Acemoglu and A. Ozdaglar, "Competition and Efficiency in Congested Markets", Mathematics of Operations Research 32(1) (2007), 1–31, read in the published version: Theorems 5.1 and 5.2, Example 5.2, Definition 4.1, Assumptions 2.1, 4.1 and 4.2, and Proposition 4.4.
