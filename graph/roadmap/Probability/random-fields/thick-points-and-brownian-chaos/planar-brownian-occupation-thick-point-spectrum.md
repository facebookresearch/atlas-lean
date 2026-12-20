# Hausdorff dimension and maximum of planar Brownian thick points

Planar Brownian occupation time has thick-point spectrum $2-a$, with time-coordinate spectrum $1-a/2$. The largest rescaled occupation of a small disk converges to $2$ almost surely.

Let $B$ be standard planar Brownian motion started at $0$, and let $\theta=\inf\{t\ge0:|B_t|=1\}$. Put

$$
Z_\varepsilon(x)=\frac{\mu_\theta(D(x,\varepsilon))}{\varepsilon^2(\log(1/\varepsilon))^2}.
$$

Almost surely $\lim_{\varepsilon\downarrow0}\sup_{x\in D(0,1)}Z_\varepsilon(x)=2$. On this event, no point of $D(0,1)$ has limsup thickness greater than $2$. For each fixed $0<a\le2$, almost surely

$$
\begin{aligned}
\dim_{\mathrm H}\{x\in D(0,1):\lim_{\varepsilon\downarrow0}Z_\varepsilon(x)=a\}&=2-a,\\
\dim_{\mathrm H}\{x\in D(0,1):\limsup_{\varepsilon\downarrow0}Z_\varepsilon(x)\ge a\}&=2-a,\\
\dim_{\mathrm H}\{t\in[0,\theta]:\lim_{\varepsilon\downarrow0}Z_\varepsilon(B_t)=a\}&=1-a/2.
\end{aligned}
$$

Here $\dim_{\mathrm H}\varnothing=0$; the dimension statements at $a=2$ do not assert nonemptiness. For the spatial dimension statements, the unit disk and stopping circle can be replaced by the disk and circle of any fixed radius $R>0$. In the fixed-time versions of the spatial spectrum and the maximum, use $\mu_T$ for deterministic $T>0$ and keep the spatial centers in the unit disk.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md).
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md).

## Proof depends on

- [Covering upper bounds for Brownian thick points](brownian-thick-set-covering-upper-bounds.md).
- [Multiscale lower bound for exact Brownian thick points](brownian-thick-set-dimension-lower-bound.md).

## Expansion

Add Kaufman's uniform dimension-doubling theorem for planar Brownian images of time sets, cited in Remark (4). The uniform statement is needed because the thick times depend on the path. Use it to separate the time-coordinate equality from the spatial spectrum. For the maximum, use the covering bound and exact-level sets with parameters increasing to $2$; no exact-level set is required to be nonempty at $a=2$. Keep the fixed-time and rescaling variants within the scope of the remarks to Theorems 1.2–1.3.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Theorems 1.2–1.3, equations (1.5), (1.8), (1.9), and Remarks (3), (4), and (6), including (1.13).
