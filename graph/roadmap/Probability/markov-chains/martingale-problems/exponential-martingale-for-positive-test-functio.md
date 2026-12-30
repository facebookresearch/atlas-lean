# Exponential martingale of a positive test function in a martingale problem

Let $X$ solve the [martingale problem](martingale-problems-generic-definition.md) for $L$ with respect to $(\mathcal F_t)$, with càdlàg or continuous paths in $E$. Let $g\in\mathcal D(L)$ satisfy $g\ge c$ on $E$ for a constant $c>0$; as for all test functions, $g$ and $Lg$ are bounded and measurable. Then

$$Z_t=\frac{g(X_t)}{g(X_0)}\exp\Bigl(-\int_0^t\frac{Lg}{g}(X_s)\,ds\Bigr)$$

is an $(\mathcal F_t)$-martingale with $Z_0=1$, and $0\le Z_t\le\frac{\lVert g\rVert_\infty}{c}\,e^{t\lVert Lg\rVert_\infty/c}$, so it is bounded on bounded time intervals. A typical case is a diffusion on $[0,1]$ with $\mathcal D(L)\supseteq C^2([0,1])$ and $g\in C^2([0,1])$ strictly positive.

If $g$ is constant and $Lg=0$, then $Z\equiv1$.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Product rule for martingale-problem martingales and continuous finite-variation factors](product-rule-for-mp-martingales-and-continuous-f.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Ch. 4, Sec. 3 (exponential martingales for martingale problems).
