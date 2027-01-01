# Fourier martingales for a continuous local martingale with identity bracket matrix

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space
with right-continuous filtration and all null sets in $\mathcal F_0$. Let $M=(M^1,\ldots,M^d)$ start at
zero, with each coordinate a continuous $(\mathcal F_t)$-local martingale. Suppose that almost surely,
for all $t\ge0$, each coordinate has quadratic variation $t$ and each pair of distinct coordinates has
quadratic covariation zero.

For every $u\in\mathbb R^d$, write $u\cdot x$ for the Euclidean inner product and $\|u\|$ for its
associated norm. With $i^2=-1$, the process

$$
Z_t(u)=\exp\left(i u\cdot M_t+\tfrac12\|u\|^2t\right),\qquad t\ge0,
$$

is a continuous complex-valued $(\mathcal F_t)$-martingale: its real and imaginary parts are true
martingales. It starts at $1$ and is bounded on each deterministic interval $[0,T]$ by
$\exp(\|u\|^2 T/2)$ in absolute value.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Quadratic variation of a projection with identity bracket matrix](bracket-of-a-martingale-projection.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md), for the spatial function $x\mapsto e^{ix}$ on the real line.
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md), for the bounded case on each finite horizon.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for expectations on events in the past.
- [Product rule in integral form](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md), for the deterministic exponential factor, component by component.

## Sources

- D. Chua, [*Part III — Stochastic Calculus and Applications*](https://dec41.user.srcf.net/notes/III_L/stochastic_calculus_and_applications.pdf), notes on R. Bauerschmidt's lectures, Lent 2018, §2.2, pp. 11 and 14 (usual conditions and bounded local martingales), and §3.6, pp. 35–36, the process $Z$ in the proof of Lévy's characterization.
