# Finite invariant measure for the time-one map

Let $K_E$ be the fixed-end FPUT sublevel at $E\in\mathbb R$ for $N\ge1$ and either $\beta>0$ or $\alpha=\beta=0$. Let $T=\varphi_1$ be the time-one map and let $\lambda$ be Lebesgue measure on $\mathbb R^{2N}$. The measure $\lambda_E$ given on Borel sets by $\lambda_E(B)=\lambda(B\cap K_E)$ has finite total mass and satisfies

$$
\lambda_E(T^{-1}(B))=\lambda_E(B)
$$

for every Borel $B$. No normalization or positive lower bound on $\lambda(K_E)$ is assumed.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)
- [The maximal flow of a smooth autonomous vector field](maximal-autonomous-flow.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Compact energy sublevels of a confined FPUT chain](compact-energy-regions-of-the-fput-chain.md)
- [Invariance of FPUT energy sublevels in both time directions](invariance-of-fput-energy-regions.md)
- [Phase volume under the FPUT time maps](phase-volume-of-the-fput-chain.md)
- [Measurability of compact sets in a Hausdorff space](compact-sets-are-measurable.md)
- [Measure bound for a compact set](finite-volume-on-compact-sets.md)
- [When restriction gives a finite measure](finite-measure-after-restriction.md)
- [Measure-preserving maps restricted to a preimage](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/orbit-averages-in-discrete-and-continuous-time/birkhoff-averages-on-infinite-measure-spaces/restrict-preimage.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS (2012); read in the author’s preliminary version: §8.3, (8.47) and Theorem 8.10, pp. 240–241.
- [Mathlib, `MeasureTheory.MeasurePreserving.restrict_preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L77-L79). Restriction to the preimage of a measurable set.
- [Mathlib, `MeasureTheory.isFiniteMeasure_restrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L40-L41). Finiteness of a restriction.
