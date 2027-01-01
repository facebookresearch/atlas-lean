# Compact energy sublevels of a confined FPUT chain

Let $N\ge1$, let $\alpha,\beta$ be real and suppose $\beta>0$ or $\alpha=\beta=0$. For the fixed-end chain the set $K_E=\{(q,p):H(q,p)\le E\}$ is compact in $\mathbb R^{2N}$ for every real $E$, including thresholds for which $K_E$ is empty.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Boundedness of the fixed-end energy regions](boundedness-of-fixed-end-energy-regions.md)
- [Closed comparison set of continuous maps](closed-comparison-set.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- [Mathlib, `Metric.isCompact_iff_isClosed_bounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L340-L342). Closed and bounded criterion in the phase space.
- [Mathlib, `isClosed_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L444-L446). Closedness of a continuous comparison.
