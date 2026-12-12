# Invariant measures with Bernoulli noise

Let $X_F\subseteq A^{\mathbb Z^d}$ be presented by finitely many forbidden patterns on a finite alphabet, and let $X_{\widetilde F}$ be its obscured-site extension. Write $\mathcal M_F$ and $\mathcal M_{\widetilde F}$ for the Borel probability measures supported on the respective shifts and invariant under all lattice translations. The maps $\pi_1,\pi_2$ read the symbol and the obscuration bit, respectively, at every site.

For $0\leq\epsilon\leq 1$, the noisy measures on symbols are

$$
\mathcal M_F^{\mathcal B}(\epsilon)=\{(\pi_1)_*\lambda:\lambda\in\mathcal M_{\widetilde F},\ (\pi_2)_*\lambda=\operatorname{Bern}(q)^{\otimes\mathbb Z^d}\text{ for some }0\leq q\leq\epsilon\}.
$$

The bits are independent across sites with common probability $q$ of obscuration; the definition does not require the bits to be independent of the symbols.

## Depends on

- [Obscured-site extension of a subshift of finite type](obscured-site-extension.md)
- [Bernoulli product measure](../../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Definition 2.3.
