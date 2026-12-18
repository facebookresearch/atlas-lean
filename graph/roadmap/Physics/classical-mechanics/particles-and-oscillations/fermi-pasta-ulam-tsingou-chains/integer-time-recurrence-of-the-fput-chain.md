# Poincaré recurrence of FPUT phase points at integer times

Let $N\ge1$ and $\alpha,\beta\in\mathbb R$ with $\beta>0$ or $\alpha=\beta=0$. Let $\varphi_t$ be the fixed-end Fermi–Pasta–Ulam–Tsingou flow. For Lebesgue-almost every $x\in\mathbb R^{2N}$, for every $\varepsilon>0$ and every integer $m\ge1$ there is an integer $k\ge m$ with $\|\varphi_k(x)-x\|_2<\varepsilon$. Equivalently,

$$
\liminf_{k\to\infty}\|\varphi_k(x)-x\|_2=0
$$

over positive integers. The distance is in both positions and momenta. No bound on the waiting time is asserted.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [The maximal flow of a smooth autonomous vector field](maximal-autonomous-flow.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Composition of flow maps](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md)
- [Energy sublevel of the fixed-end FPUT chain](fixed-end-energy-region.md)
- [Invariance of FPUT energy sublevels in both time directions](invariance-of-fput-energy-regions.md)
- [Phase volume under the FPUT time maps](phase-volume-of-the-fput-chain.md)
- [Finite invariant measure for the time-one map](time-one-measure-on-energy-regions.md)
- [Returns to measurable sets in an FPUT energy region](repeated-returns-in-an-fput-energy-region.md)
- [Invariant Cover Recurrence](../../../../Dynamics/not-yet-classified/ae-frequently-mem-nhds-of-invariant-cove.md)
- [Almost sure neighborhood recurrence for a conservative map](conservative-returns-to-neighborhoods.md)

## Sources

- T. Dauxois, M. Peyrard and S. Ruffo, [*The Fermi–Pasta–Ulam numerical experiment: history and pedagogical perspectives*](https://arxiv.org/pdf/nlin/0501053v2), European Journal of Physics 26 (2005), S3–S11; read in arXiv:nlin/0501053v2, whose numbering and pages are used: §5, p. 7, for the distinction between phase-point recurrence and the numerical return of mode energy.
- [`MeasureTheory.MeasurePreserving.ae_frequently_mem_nhds_of_invariant_cover`](https://github.com/facebookresearch/atlas-lean/blob/841da85bb595aa8ceea10e2311c72da7d2c819d5/library/MathlibExt/Dynamics/Ergodic/InvariantCoverRecurrence.lean#L29-L41), recurrence of iterates under a countable invariant cover of finite-measure sets.
- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS (2012); read in the author’s preliminary version: §6.2, (6.11), p. 189, for integer iterates of the flow.
