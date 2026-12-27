# Wardrop equilibria are the minimizers of the Beckmann potential

In a nonatomic routing instance with finitely many edges, finitely many commodities and finitely many allowed paths, real demands $r$ (nonnegativity follows from feasibility whenever a feasible flow exists), no edge capacities, and edge latency functions $\ell_e$ that are continuous and nondecreasing on $[0, \infty)$, a feasible flow is a Wardrop equilibrium if and only if it is a global minimum of the Beckmann potential $\Phi(f) = \sum_e \int_0^{f_e} \ell_e(x)\,dx$ over feasible flows. If every $\ell_e$ is strictly increasing on $[0,\infty)$, any two feasible Wardrop equilibria for the same demand have identical edge flows.

## Background

- [Existence of Wardrop equilibria](exists-is-wardrop.md): existence of equilibria by minimizing the potential.

## Sources

- N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, chapter 18 (T. Roughgarden), Theorem 18.8 and Proposition 18.11. Roughgarden assumes nonnegative demands and nonnegative edge costs; the statement without a separate demand-sign hypothesis is derived here. Proposition 18.11 gives the minimizer characterization, and Theorem 18.8(b) gives equality of equilibrium edge costs; strict increase then gives equality of edge loads.
