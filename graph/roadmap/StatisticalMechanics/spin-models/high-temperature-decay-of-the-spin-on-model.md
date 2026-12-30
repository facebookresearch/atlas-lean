# Exponential decay of correlations of the spin O(n) model at high temperature

Let $G$ be a finite simple graph in which every vertex has degree at most $\Delta$, where $\Delta \ge 2$. Let
$n \ge 1$, $\beta \ge 0$ and $p = 1 - e^{-2\beta}$, and suppose that $(\Delta - 1)p < 1$. In the
[spin $O(n)$ model](spin-on-model-on-a-finite-graph.md) on $G$ at inverse temperature $\beta$, for any two
distinct vertices $x, y$ at graph distance $d(x, y)$,

$$
|\rho_{x,y}| \le \frac{\Delta}{\Delta - 1} \cdot \frac{\bigl((\Delta - 1)p\bigr)^{d(x,y)}}{1 - (\Delta - 1)p},
$$

and $\rho_{x,y} = 0$ if $x$ and $y$ are in different connected components of $G$. The bound does not depend on
the size of $G$ or on $n$.

On the planar torus $\mathbb{T}_L^2$ one can take $\Delta = 4$. So correlations decay exponentially in
$\|x - y\|_1$, uniformly in $L$, for every $\beta < \tfrac12 \log \tfrac32$.

## Expansion

A good expansion adds pages for the two steps of the proof: the expansion of the Gibbs weight over edge
sets, with the vanishing of the terms in which $x$ and $y$ are not connected, and the comparison of the
resulting random edge set with independent bond percolation of parameter $p$.

## Depends on

- [Spin O(n) model on a finite graph and on the planar torus](spin-on-model-on-a-finite-graph.md)

## Sources

- The bound is derived here from the definition of the model.
