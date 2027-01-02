# No invariant mass on sets that the chain leaves

Let $(E,\mathcal E)$ be a measurable space, let $\kappa$ be a Markov kernel on $E$, and let $\kappa^n$ be its $n$-step kernel, so that $\kappa^n(x,B)$ is the probability that the chain started at $x$ is in $B$ at the time $n$.

1. Let $\mu$ be an [invariant](applying-one-transition-leaves-the-measure-uncha.md) probability measure of $\kappa$ and let $B\in\mathcal E$. If $\kappa^n(x,B)\to0$ as $n\to\infty$ for $\mu$-almost every $x$, then $\mu(B)=0$.
2. Let $B_1,B_2,\dots\in\mathcal E$ be sets with the union $E$. If $\kappa^n(x,B_k)\to0$ as $n\to\infty$ for every $k$ and every $x\in E$, then $\kappa$ has no invariant probability measure.

No topology on $E$, no irreducibility and no moment condition is assumed.

## Depends on

- [Applying one transition leaves the measure unchanged](applying-one-transition-leaves-the-measure-uncha.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Find a place in a textbook on Markov chains for the statement, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
