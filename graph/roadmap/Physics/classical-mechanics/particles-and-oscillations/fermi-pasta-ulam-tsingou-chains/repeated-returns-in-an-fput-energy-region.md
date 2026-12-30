# Returns to measurable sets in an FPUT energy region

For the fixed-end FPUT chain with $N\ge1$ and either $\beta>0$ or $\alpha=\beta=0$, let $\varphi_t$ be its Hamiltonian flow and $\lambda$ Lebesgue measure. Fix $E\in\mathbb R$. For each Lebesgue measurable set $A\subseteq K_E$, for $\lambda$-almost every $x\in A$ there are infinitely many positive integers $k$ with $\varphi_k(x)\in A$. The exceptional null set may depend on $A$.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [The maximal flow of a smooth autonomous vector field](maximal-autonomous-flow.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)
- [Measurability up to a null set](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/null-measurable-subset.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Composition of flow maps](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md)
- [Finite invariant measure for the time-one map](time-one-measure-on-energy-regions.md)
- [Poincaré recurrence theorem](../../../../Dynamics/ergodic-theory/ae-frequently-mem-of-mem.md)
- [Conservativity of a map preserving finite measure](finite-measure-implies-conservativity.md)
- [Repeated returns to a null-measurable set](conservative-returns-to-a-set.md)
- [Passing from restricted measure to an almost-everywhere implication](almost-everywhere-on-a-restricted-set.md)

## Sources

- [`MathlibExt.Dynamics.Ergodic.PoincareRecurrence.ae_frequently_mem_of_mem`](https://github.com/facebookresearch/atlas-lean/blob/841da85bb595aa8ceea10e2311c72da7d2c819d5/library/MathlibExt/Dynamics/Ergodic/PoincareRecurrence.lean#L37-L45), finite-measure recurrence for measurable sets.
- [Mathlib, `MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Conservative.lean#L158-L164). Recurrence including sets measurable up to null sets.
- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS (2012); read in the author’s preliminary version: §6.2, (6.11), p. 189, for integer iterates of the flow.
