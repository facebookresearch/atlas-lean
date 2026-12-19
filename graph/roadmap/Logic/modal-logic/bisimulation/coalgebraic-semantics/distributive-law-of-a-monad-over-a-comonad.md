# Distributive law of a monad over a comonad

Let $(\Sigma^*, \eta, \mu)$ be a monad and $(B^\infty, \varepsilon, \delta)$ a comonad on the same category. A *distributive law* of the monad over the comonad is a [natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md) $\lambda \colon \Sigma^* B^\infty \Rightarrow B^\infty \Sigma^*$ such that
1. $\lambda \circ \eta B^\infty = B^\infty \eta$;
2. $\varepsilon \Sigma^* \circ \lambda = \Sigma^* \varepsilon$;
3. $\lambda \circ \mu B^\infty = B^\infty \mu \circ \lambda \Sigma^* \circ \Sigma^* \lambda$;
4. $\delta \Sigma^* \circ \lambda = B^\infty \lambda \circ \lambda B^\infty \circ \Sigma^* \delta$.

## Depends on

- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

None.

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8); read in arXiv:1408.1458v1, <https://arxiv.org/abs/1408.1458v1>: Section 2.4, Definition 9.
