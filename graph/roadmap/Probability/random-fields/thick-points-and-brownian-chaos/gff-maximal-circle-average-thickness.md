# Maximal circle-average thickness of the planar GFF

Let $D\subsetneq\mathbb C$ be a bounded simply connected domain with smooth boundary. Let $h$ be the continuum zero-boundary Gaussian free field on $D$ with jointly continuous circle averages $h_\varepsilon(x)$ of variance $\log(1/\varepsilon)+\log\operatorname{CR}(x;D)$, where $\operatorname{CR}(x;D)$ is the conformal radius at $x$. Use radii $0<\varepsilon<\operatorname{dist}(x,\partial D)$.

Almost surely,

$$
\sup_{x \in D} \limsup_{\varepsilon \downarrow 0} \frac{h_\varepsilon(x)}{\log(1/\varepsilon)} = 2.
$$

For every $\gamma>2$, the upper thick-point set

$$
\mathcal T^+_\gamma(D)=\left\{x\in D:
\limsup_{\varepsilon\downarrow0}\frac{h_\varepsilon(x)}{\log(1/\varepsilon)}\ge\gamma\right\}
$$

is almost surely empty.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)

## Proof depends on

- [Upper bound for limsup thick points of the GFF](gff-limsup-thick-points-upper-bound.md)
- [Lower bound and critical points for exact GFF thickness](gff-exact-thick-points-lower-bound.md)
- [Countable conjunction commutes with almost everywhere](../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, p. 8, normalization of $B$; §3, p. 12, Lemma 3.1 for emptiness at each fixed supercritical level, and p. 15, Lemma 3.4 for infinitely many exact critical points.
- Mathlib, [`MeasureTheory.ae_all_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L151-L153), for countably many almost-sure assertions.
