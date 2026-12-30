# Evaluation maps on the Skorokhod space

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of paths $x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$, let $\Lambda_T$ be the set of increasing homeomorphisms of $[0,T]$, and put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr),\qquad x,y\in D([0,T],E).
$$

Give $D([0,T],E)$ the topology of the metric $d$ and its Borel $\sigma$-algebra, and for $t\in[0,T]$ let $\pi_t(x)=x(t)$.

1. The maps $\pi_0$ and $\pi_T$ are continuous.
2. For $0 < t < T$, the map $\pi_t$ is continuous at $x$ if and only if the path $x$ is continuous at $t$.
3. For every $t\in[0,T]$, $\pi_t$ is Borel measurable from $D([0,T],E)$ to $E$.

## Expansion

A good expansion starts by checking the case of real paths on $[0,1]$ against Theorem 12.5 of the source below. It then states:

- the bound $r(x(t),y(t))\le d(x,y)$ for $t\in\{0,T\}$, since time changes fix $0$ and $T$;
- the continuity of $\pi_t$ at a path continuous at $t$, and its failure at a jump, by time changes that move $t$ to $t-1/n$;
- the measurability of $\pi_t$, through the continuous maps $x\mapsto\varepsilon^{-1}\int_t^{t+\varepsilon}f(x(s))\,ds$ for bounded Lipschitz $f$.

## Depends on

- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)

## Proof depends on

- [A càdlàg path has at most countably many discontinuities](countable-discontinuities-of-cadlag-paths.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Theorem 12.5, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
