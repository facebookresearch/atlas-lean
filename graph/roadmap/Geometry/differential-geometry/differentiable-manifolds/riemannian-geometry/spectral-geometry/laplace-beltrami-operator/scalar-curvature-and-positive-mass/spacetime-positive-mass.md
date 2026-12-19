# Spacetime positive mass with integrable densities

Let $3\le n\le7$ and let $(M^n,g,k)$ be complete initial data on a smooth
manifold without boundary, with $g$ locally $C^{2,\alpha}$ and $k$ locally
$C^{1,\alpha}$ for some $0<\alpha<1$. Outside a compact set suppose $M$
is a finite disjoint union of ends with coordinates onto exteriors of
Euclidean balls. For some $\tau>(n-2)/2$, require on each end, with
$r=|x|$ and $\delta$ the Euclidean metric,

$$
\begin{aligned}
\partial^I(g_{ij}-\delta_{ij})&=O(r^{-\tau-|I|}) && (|I|\le2),\\
\partial^I k_{ij}&=O(r^{-1-\tau-|I|}) && (|I|\le1).
\end{aligned}
$$

Here $I$ is a coordinate multi-index. Suppose $\mu$ and $|J|_g$ are
integrable for Riemannian volume and $\mu\ge |J|_g$ pointwise. Then on
every end the ADM energy $E$ and linear momentum $P$ satisfy

$$
E\ge |P|\ge 0,
$$

with the Euclidean norm on momentum space. No spin or extra trace-decay
assumption is imposed.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)
- [ADM energy and momentum (sphere fluxes)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)

## Proof depends on

- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [Harmonic asymptotics of the metric and momentum tensor](harmonic-asymptotics-momentum-tensor.md)
- [Outer expansion and stability of marginally outer trapped hypersurfaces](mots-stability-operator.md)
- [Horizontal barriers for the outer expansion](horizontal-mots-barriers.md)
- [Ordered stable MOTS spanning a cylinder](ordered-cylinder-mots.md)
- [Complete limit of the cylinder MOTS](complete-mots-limit.md)
- [Stability inequality on an arbitrary cylinder limit](mots-limit-stability.md)
- [Vertical boundary flux on a coordinate cylinder](vertical-boundary-flux.md)
- [Choosing a height by vertical flux variation](mots-height-selection.md)
- [Stability for tests asymptotic to one](mots-stability-at-one.md)

## Informally uses

- [Spacetime positive mass for weighted initial data](spacetime-mass-weighted-data.md) — the proof after approximation, not its conclusion.

## Expansion

Use the density theorem for integrable densities (Lee–Lesourd–Unger,
Theorem 3.7, with empty boundary). Under the counterexample assumption
$E<|P|$, obtain strict dominance and harmonic asymptotics while preserving
that inequality. This approximation is a separate step: the weighted
density theorem assumes Hölder decay of the densities. Reuse the MOTS
argument of the weighted theorem **after** approximation, including the
additional sphere barriers in the other ends (§4.1).

## Sources

- D. A. Lee, M. Lesourd and R. Unger, [*Density and positive mass theorems for initial data sets with boundary*](https://arxiv.org/abs/2112.12017v2), Comm. Math. Phys., published version on arXiv:2112.12017v2 (2022), §1, p. 2 and Theorem 1.3, boundaryless case explicitly discussed on p. 3; Definition 2.1, p. 5; Definition 2.5, p. 8; Theorem 3.7, p. 18; §4.1, pp. 20–21.
- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, §2, Definition 3, p. 6 (ADM flux conventions); §§3–5, pp. 10–30 (argument after approximation).
