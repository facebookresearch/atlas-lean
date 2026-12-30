# Hawking's black-hole area theorem

**Theorem (Chruściel, Delay, Galloway and Howard, Theorem 1.1).** In a strongly asymptotically predictable four-dimensional spacetime satisfying the null convergence condition, the area of the cross-sections of the future event horizon by Cauchy surfaces never decreases toward the future.

Setting. $(M, g)$ is a smooth, time-oriented, four-dimensional Lorentzian manifold of signature $(-, +, +, +)$ that is asymptotically flat at future null infinity: it has a conformal completion $(\widetilde M, \tilde g)$, with $M \subseteq \widetilde M$ open and $\tilde g = \Omega^2 g$ on $M$ for a smooth $\Omega > 0$, whose boundary contains future null infinity $\mathscr{I}^+$. Its **black-hole region** is $B = M \setminus J^-(\mathscr{I}^+)$, where $J^-$ denotes the causal past in the conformal completion, and the **future event horizon** is $H = \partial B \cap M$. The spacetime is **strongly asymptotically predictable** if there is an open set $\widetilde V \subseteq \widetilde M$ of the conformal completion with $\overline{J^-(\mathscr{I}^+)} \cap M \subseteq \widetilde V$ such that $(\widetilde V, \tilde g)$ is globally hyperbolic ([causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)). Assume the [null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md) $R_{ab}k^a k^b \ge 0$ for every null vector $k$, which under Einstein's equation is the null energy condition $T_{ab}k^ak^b \ge 0$.

**Statement.** Let $\Sigma_1, \Sigma_2$ be spacelike [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md) of $(\widetilde V, \tilde g)$ with $\Sigma_2 \subseteq J^+(\Sigma_1)$ ([causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)). Then the two-dimensional area of $H \cap \Sigma_2$ with respect to the physical metric $g$ is at least that of $H \cap \Sigma_1$:

$$
\operatorname{Area}(H \cap \Sigma_2) \ge \operatorname{Area}(H \cap \Sigma_1) .
$$

For a smooth horizon this is the usual area of the smooth surfaces $H \cap \Sigma_i$; the nonsmooth case is described under Expansion.

## Depends on

- [Lorentzian causal hierarchy of spacetimes](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)
- [Chronological and causal futures and the push-up property](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)

## Proof depends on

- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Pushforward of Hausdorff measure by an isometry](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/pushforward-of-hausdorff-measure-by-an-isometry.md): the measure of a metric subspace viewed on the ambient space.

## Expansion

- Conformal completions and future null infinity $\mathscr{I}^+$ for asymptotically flat spacetimes.
- Strong asymptotic predictability, the black-hole region and its event horizon.
- The closed, achronal Lipschitz hypersurface structure of $H$ and its null generators with no future endpoints in $M$.
- Nonnegative expansion of the generators and the deformation of a section into $J^-(\mathscr{I}^+)$.
- Area of a nonsmooth section $H\cap\Sigma_i$ as two-dimensional [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): the distance induced by $g$ on the spacelike slice, the normalization for physical area and the relation between the section and the slice ([Pushforward of Hausdorff measure by an isometry](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/pushforward-of-hausdorff-measure-by-an-isometry.md)).
- The precise hypotheses for area comparison without a smooth horizon and their relation to the stated assumptions.
- The second law of black-hole mechanics and the mass-loss bound in terms of the [Christodoulou irreducible mass of a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-irreducible-mass.md).

## Sources

**Support gap (2026-12-21).** All four references below are unread, and no proof is linked for this formulation. The area theorem remains on hold pending a checked source or proof for the exact hypotheses above.

- P. T. Chruściel, E. Delay, G. J. Galloway and R. Howard, "Regularity of horizons and the area theorem", *Annales Henri Poincaré* 2 (2001), 109–178, Theorem 1.1 (not read; unverified).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, §9.2 (not read; unverified).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, §§12.1–12.2 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §27.10 (not read; unverified).
