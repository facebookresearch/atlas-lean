# Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of càdlàg paths $x:[0,T]\to E$ (right-continuous on $[0,T)$, with left limits on $(0,T]$) and $\Lambda_T$ the set of increasing homeomorphisms $\lambda$ of $[0,T]$. The J1 metric is

$$d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr).$$

Then:

- the inclusion $C([0,T],E)\to D([0,T],E)$, with the uniform metric on $C([0,T],E)$, is $1$-Lipschitz and a topological embedding;
- for each $t\in[0,T]$ the evaluation $\pi_t(x)=x(t)$ is Borel measurable, and $\pi_t$ is continuous at every $x$ that is continuous at $t$ (in particular $\pi_0$ and $\pi_T$ are continuous).

For $E=\mathbb R$ with $r(a,b)=|a-b|$ this is the [Skorokhod space of real paths](skorokhod-space-d-0-t-with-j1-metric.md).

## Depends on

- [Skorokhod space D[0,T] with J1 metric](skorokhod-space-d-0-t-with-j1-metric.md)
- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)
- [J1 convergence to a continuous path is uniform convergence](j1-convergence-to-a-continuous-path-is-uniform.md)
- [Evaluation maps on the Skorokhod space](evaluation-maps-on-skorokhod-space.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)

## Expansion

A good expansion starts by finding the exact places in Section 12 of the source below for the metric, the comparison with uniform convergence and the evaluation maps, for real paths on $[0,1]$. The three claims for paths in a metric space have pages of their own, listed under Proof depends on. What is left is to give the definition and these claims separate pages.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), <https://en.wikipedia.org/wiki/Convergence_of_Probability_Measures> (book description), Chapter 3 (the Skorokhod topology).
