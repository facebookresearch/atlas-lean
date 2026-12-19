# Improved regularity for two KPZ solutions driven by the same noise

Let $h_t$ and $\bar h_t$ be [periodic rough-path KPZ solutions](../hairer-kpz-regularity-and-renormalized-solution.md) from two Hölder continuous initial profiles, driven by the same realization of the enhanced white noise. Write $\Phi$ for the convolution associated to that realization in [Hairer’s enhanced data space](kpz-enhanced-data-space.md). At every positive time $t$ strictly before the smaller of the two lifetimes, for every $\beta>0$,

$$
h_t-\bar h_t\in C^{3/2-\beta},\qquad
e^{-2\lambda\Phi_t}\,\partial_x(h_t-\bar h_t)\in C^{1-\beta}.
$$

These are spatial regularity assertions for the difference, not regularities of the individual heights.

## Depends on

- [Rough-path solution map for the 1D KPZ equation](../hairer-kpz-regularity-and-renormalized-solution.md)
- [Hairer’s KPZ enhanced data space](kpz-enhanced-data-space.md)

## Proof depends on

- [Spatial regularity of Hairer’s periodic KPZ solution](kpz-solution-spatial-regularity.md)

## Expansion

Record the cancellation of the shared enhancement-dependent correction in (11) and the spatial Hölder regularity of the exponential weight used to recover the regularity of the height difference.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), Corollary 1.4, (12) and its proof, p. 568; Theorem 1.3 and Remark 1.7, p. 567.
