# Spherical kernel-potential drift for actual Gaussian rows

Use the spherical reference law $\sigma_d$ on $\mathbb R^d$, the kernel potential $\Phi$ and the outgoing law of a block rule from the [spherical potential model](../models/gaussian-block-spherical-potential.md), with $k=\lfloor d/16\rfloor$ rows per block. For a probability measure $\mu$ on $\mathbb R^d\times[N]$, where $[N]$ is a set of $N$ states, let $\mu_v$ be the signal component of state $v$ (the image of $\mu$ restricted to $\mathbb R^d\times\{v\}$) and put

$$
\overline\Phi(\mu)=\sum_{v\in[N]}\mu_v(\mathbb R^d)\,\Phi\bigl(\mu_v(\mathbb R^d)^{-1}\mu_v\bigr),
$$

so that a state of mass zero contributes zero. A block rule $P$ gives, for each state $v$, each $k\times d$ matrix $X$ and each label vector $y\in\mathbb R^k$, nonnegative numbers $P(v,X,y;w)$, $w\in[N]$, that are measurable in $(v,X,y)$ and sum to one over $w$. Its outgoing law $\mu'$ draws $(s,v)\sim\mu$ and an independent matrix $X$ with independent standard Gaussian entries, draws $w$ with probability $P(v,X,Xs;w)$ from the exact labels $Xs$, and keeps $(s,w)$.

There are $C>0$ and $d_0$ such that for every $d\ge d_0$, every $N\ge1$ with $\log N\le d^2$, every probability measure $\mu$ on $\mathbb R^d\times[N]$ whose signal marginal is $\sigma_d$, and every block rule $P$,

$$
\overline\Phi(\mu')\le\overline\Phi(\mu)+Cd.
$$

**Conventions.** The new state depends on the exact rows and labels of the block, not only on the incoming state, and the posteriors are those of finitely many states.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Standard Gaussian test matrix](../../../../LinearAlgebra/matrix-decompositions/randomized-range-finder/frobenius-error/gaussian-matrix-law.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Explicit drift bound for the spherical kernel potential](explicit-drift-bound.md)

## Sources

- OpenAI, [`OAI.KernelPotential.actual_row_drift`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/Main.lean#L97-L103), proving the statement [`DriftStatement`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L194-L198) of the [pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L145-L182).
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf) (preprint, September 27, 2026), §12.2, Proposition 12.6, p. 82; [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md).
