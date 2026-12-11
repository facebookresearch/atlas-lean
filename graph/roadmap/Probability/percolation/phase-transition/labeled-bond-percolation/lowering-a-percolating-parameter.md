# Lowering a percolating parameter on the cubic lattice

Fix either nearest-neighbor bond or site percolation on $\mathbb Z^3$. If $0<p<1$ and the probability that the origin cluster is infinite is positive at $p$, then there is $q\in[0,1]$ with $q<p$ at which the same model still has a positive probability of an infinite origin cluster. In the site model the cluster at a closed origin is empty. The lower parameter is selected for the chosen model, not required to work for both models at once.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Proof depends on

- [Finite codes for anchored planar boundary trails](anchored-planar-boundary-trails.md)
- [Finite scales below a percolating parameter](finite-scales-below-a-percolating-parameter.md)
- [Relaying a percolation connection between neighboring cubes](neighboring-cube-percolation-relay.md)

## Sources

- [The adaptive exploration's bad-set and finite-good-set estimates](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/ExplorationProbability.lean#L161-L174), and [survival and `Coarse.lower_percolating_parameter`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/ExplorationSurvival.lean#L139-L179).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §§3.2 and 6 (scale selection and exploration, under the criticality contradiction hypothesis used in the paper).
