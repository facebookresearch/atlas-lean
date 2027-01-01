# Skorokhod space D[0,T] with J1 metric

Let $T>0$ be real. Give the [space of real càdlàg paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md) $D[0,T]$ the metric whose distance is the [J1 extended distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist.md) taken as a real number. Each path is right-continuous on $[0,T)$ and has finite left limits on $(0,T]$; its value at $T$ need not equal its left limit.

Write $\Lambda_T$ for the order isomorphisms of $[0,T]$ onto itself, that is, the strictly increasing homeomorphisms fixing $0$ and $T$. For $f,g\in D[0,T]$ the metric is

$$
d(f,g)=\inf_{\varphi\in\Lambda_T}\max\Bigl(
  \sup_{0\le t\le T}|\varphi(t)-t|,\;
  \sup_{0\le t\le T}|f(t)-g(\varphi(t))|
\Bigr).
$$

Use the [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of this metric topology. The [inclusion of continuous real paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/of-continuous.md) from $C[0,T]$ with the uniform norm is [1-Lipschitz](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/lipschitz-with-of-continuous.md): for $f,g\in C[0,T]$,

$$
d(f,g)\le \sup_{0\le t\le T}|f(t)-g(t)|.
$$

## Depends on

- [Real càdlàg paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [J1 extended distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Inclusion of continuous real paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/of-continuous.md)

## Proof depends on

- [Extended distance on the path space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/edist-def.md)
- [Zero distance to the same path](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-self.md)
- [Symmetry](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-comm.md)
- [Triangle inequality](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-triangle.md)
- [Finiteness of the J1 distance](j1-distance-is-finite.md)
- [The J1 distance separates real càdlàg paths](j1-distance-separates-paths.md)
- [The inclusion of continuous paths is 1-Lipschitz](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/lipschitz-with-of-continuous.md)

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), equation (12.13) (J1 metric).
- S. Sagitov, [*Weak Convergence of Probability Measures*](https://arxiv.org/abs/2007.10293v1), lecture notes (2020), Definitions 6.1, 6.16 and 6.18 and Lemma 6.22 (pp. 25, 27–28) for $d$ on $[0,1]$; §9.1, opening paragraph and the proof of Lemma 9.2 (p. 42), for $D^T$, $\Lambda_T$ and $d_T$ on finite horizons.
- A. Søjmark and F. Wunderlich, [*Weak Convergence of Stochastic Integrals on Skorokhod Space in Skorokhod’s J1 and M1 Topologies*](https://arxiv.org/abs/2309.12197v4), preprint (2026), Appendix A, Definition A.1 and the discussion of (A.1), p. 34 (finite-horizon metric, $k=1$, $x=g$, $y=f$).
- Mathlib, [`OrderIso.toHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/MonotoneContinuity.lean#L278-L295) and [`OrderIso.map_bot'` and its dual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Hom/Basic.lean#L1373-L1382) for time changes; [`EMetricSpace.toMetricSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Basic.lean#L84-L89) for the real metric from a finite extended metric.
- ATLAS, [*Martingale functional CLT in the Skorokhod space*](https://github.com/facebookresearch/atlas-lean/blob/8d287073cd1eee563289b8e98a4228349aeb9927/library/MathlibExt/Probability/Martingale/FunctionalCLT.lean#L102-L219), `skorokhodEDist`, `SkorokhodSpace`, its extended pseudometric and Borel structure, and `SkorokhodSpace.lipschitzWith_ofContinuous`.
