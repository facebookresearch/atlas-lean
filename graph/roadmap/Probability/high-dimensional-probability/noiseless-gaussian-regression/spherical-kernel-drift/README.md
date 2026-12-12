# Spherical kernel-potential drift for actual Gaussian rows

For every sufficiently large dimension $d$, let the joint probability law of the signal and the incoming state have spherical signal marginal. If both state spaces have at most $N\ge1$ states with $\log N\le d^2$, then a fresh block of $\lfloor d/16\rfloor$ independent standard Gaussian rows, independent of the signal and incoming state, together with its exact labels, raises the state-averaged [spherical kernel potential](../models/gaussian-block-spherical-potential.md) by at most $Cd$ under any measurable randomized transition rule using the incoming state, rows and labels. The constant $C$ is absolute.

## Idea

The potential subtracts from the relative entropy of a posterior the logarithm of an inverse-distance average, and the drift bound limits its growth over one block of observations. In the cited proof the bound has explicit constants for every $d\ge16$: the outgoing posteriors are mixtures over the incoming states, mixture subadditivity removes the incoming state, each incoming state contributes a local bound, and the entropy of the incoming state is at most $\log N$.

## Statements

- [Spherical kernel-potential drift for actual Gaussian rows](actual-row-potential-drift.md)
- [Explicit drift bound for the spherical kernel potential](explicit-drift-bound.md)
- [Mass-weighted kernel potential](mass-weighted-potential.md)
- [Mixture subadditivity of the mass-weighted potential](mixture-subadditivity.md)
- [Finite-mixture convexity of the spherical kernel potential](finite-mixture-convexity.md)
- [Row-averaged response of a local transition rule](row-averaged-response.md)
- [Energy bound for one incoming state](local-energy-bound.md)
- [Row slices of a block rule](row-slice.md)
- [The signal components of an outgoing law are its row slices](outgoing-components.md)
- [Row-slice decomposition by incoming state](row-slice-decomposition.md)

## Sources

- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (preprint, September 27, 2026), §12, pp. 79–84; [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md).
