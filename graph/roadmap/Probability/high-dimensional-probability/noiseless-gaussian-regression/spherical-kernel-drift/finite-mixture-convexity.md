# Finite-mixture convexity of the spherical kernel potential

Let $\sigma_d$ and $\Phi$ be the spherical reference law and the kernel potential of the [spherical potential model](../models/gaussian-block-spherical-potential.md); a probability measure $\nu$ on $\mathbb R^d$ has bounded density when $\nu\le H\sigma_d$ for some real $H>0$. For every $d\ge16$, all weights $w_1,\dots,w_q\ge0$ with $\sum_iw_i=1$, and all probability measures $\nu_1,\dots,\nu_q$ on $\mathbb R^d$ with bounded density,

$$
\Phi\Bigl(\sum_{i=1}^qw_i\nu_i\Bigr)\le\sum_{i=1}^qw_i\,\Phi(\nu_i).
$$

Zero weights are allowed.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Expansion

Break this down into the representation of a bounded-density probability measure by a density at most $H$ with respect to $\sigma_d$, the formula $J_{\sum_iw_i\nu_i}=\sum_iw_iJ_{\nu_i}$, the joint convexity of $(x,y)\mapsto x\log(x/y)$ for $x\ge0$ and $y>0$ in its finite-sum form, and the formula $\Phi(\nu)=\int f\log(f/J_\nu)\,d\sigma_d$ for $\nu=f\sigma_d$, with the integrability of $\log J_\nu$ that $d\ge16$ provides. The cited proof uses `bounded_density_representation`, `J_mixture`, `perspective_sum_le`, `integrable_log_J` and `Phi_density_formula`.

## Sources

- OpenAI, [`OAI.KernelPotential.Coercivity.finite_convexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/Mixtures.lean#L120-L182).
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (preprint, September 27, 2026), §12, Lemma 12.1, p. 80.
