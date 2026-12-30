# An exponential tilt with small isotropic constant

There are absolute constants $A,B>0$ with the following property. Let $n\ge 1$ and let $K\subseteq\mathbb R^n$ be a convex body of volume one and center of mass zero. Set

$$
K'=\{x\in\mathbb R^n: |\langle x,y\rangle|\le 1\text{ for every }y\in K\}.
$$

For $0<\delta<1$ there is an $x\in\delta nK'$ such that the log-concave function $f(y)=e^{\langle x,y\rangle}\mathbf 1_K(y)$ and the probability measure $\mu_f$ with density $f/\int f$ satisfy

$$
\det\operatorname{Cov}(\mu_f)<(A/\delta)^n,\qquad L_f<B/\sqrt{\delta}.
$$

For this same choice of $x$, one has $e^{-\delta n}\le f(y)\le e^{\delta n}$ for every $y\in K$. Here $L_f$ uses the supremum normalization.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Center of mass](../../../ulam-s-floating-body-problem/center-of-mass.md)
- [Polar Body](../../../symmetric-mahler-volume-bound/polar-body.md)
- [The normalized exponential density](../../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/exponential-tilting-of-a-measure/the-normalized-exponential-density.md)
- [Covariance matrix](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)
- [Isotropic constant with supremum normalization](supremum-normalization-for-the-isotropic-constant.md)

## Proof depends on

- [Uniform distribution on a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)
- [Real-valued log moment generating function](../../../../../../Probability/large-deviations/cram-r-s-theorem/log-mgfvec.md)

## Expansion

- The Rogers–Shephard inequality.
- The Bourgain–Milman inequality.
- The change-of-variables formula of Lemma 3.2.
- The estimates (31) and (33)–(37).

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §2, (3), p. 3; §3, Lemmas 3.1–3.2, pp. 10–12; §4, proof of Theorem 1.1, (27)–(37), pp. 12–13 (author's pagination).
