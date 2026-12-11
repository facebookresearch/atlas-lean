# Poisson-tree supercritical advantage with the uniform null posterior

Let $d>1$ be a real number and $d\lambda^2>1$. Assume $-1/2\le\lambda\le1$. Take the uniform three-state root and an independent Poisson number of children of mean $d$ at each vertex. The initial observation is its root color. At each subsequent depth, draw each child color independently through the channel with diagonal probability $(1+2\lambda)/3$ and off-diagonal probability $(1-\lambda)/3$, recurse, and forget the order of the observed child list. On a zero-mass observation the posterior is the uniform prior; on a positive-mass observation it is the conditional root law. The advantage is the real sum of marginal mass times total variation from the uniform prior, over all possible observations at that depth. Then this sequence converges to a strictly positive real limit.

## Depends on

- [Three-state broadcast law and multiset observations](three-state-multiset-observation.md)
- [Poisson Offspring](poisson-offspring.md)

## Proof depends on

- [Finite-depth Poisson-tree advantage under matched observation laws](finite-depth-poisson-tree-advantage-agreement.md)
- [Three-state reconstruction on a Poisson tree above Kesten–Stigum](poisson-tree-above-kesten-stigum.md)

## Expansion

The first prerequisite compares the two formulas once their finite-depth conditional laws are matched, and gives the induction for matching those laws. In particular, it accounts for the uniform null posterior here and the zero coordinates in the other specification without dividing by zero. The equality is for the unconditional tree law, including extinction, not for a fixed realized tree or only for surviving trees.

The two parameter conventions agree on the supercritical range: $|\lambda|\le1$ and $1<d\lambda^2$ give $d>1$ when $d\ge0$. Once the finite-depth advantages are identified, a positive limit in the other statement transfers to this one because the sequences agree at every depth. This comparison supplies no independent supercritical estimate. Both pinned comparator theorem bodies leave their supercritical proof unfinished; the manuscript is accompanying source material, not a checked proof of either Lean statement.

## Sources

- [Claimed statement: `ThreeStateSupercritical.lean`, lines 102–105](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L102-L105)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md)
- [Accompanying manuscript: The exact reconstruction threshold for the three-state symmetric channel](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-exact-reconstruction-threshold-for-the-three-state-symmetric-channel-September-25-2026/paper.pdf)
