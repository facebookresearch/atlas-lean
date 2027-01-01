# Supremum-normalized isotropic constant at the selected tilt

There are absolute constants $A,B>0$ with the following property. Let $n\ge 1$ be an integer, let $K\subseteq\mathbb R^n$ be a convex body of Lebesgue volume one and center of mass zero, and let $0<\delta<1$. Set

$$
K'=\bigl(\operatorname{conv}(K\cup(-K))\bigr)^\circ
=\{u\in\mathbb R^n: |\langle u,y\rangle|\le 1\text{ for every }y\in K\}.
$$

There is an $x\in\delta nK'$ for which the following bounds hold simultaneously. Put

$$
f(y)=e^{\langle x,y\rangle}\mathbf 1_K(y),\qquad
Z=\int_{\mathbb R^n} f(y)\,dy,\qquad d\mu_x(y)=\frac{f(y)}{Z}\,dy.
$$

The function $f$ is log-concave on $\mathbb R^n$, and $1\le Z<\infty$. At every $y\in K$,

$$
e^{-\delta n}\le f(y)\le e^{\delta n}.
$$

For this same $x$ and the probability measure $\mu_x$,

$$
\det\operatorname{Cov}(\mu_x)<(A/\delta)^n,\qquad
L_f=\left(\frac{\sup_{y\in\mathbb R^n}f(y)}{Z}\right)^{1/n}
\bigl(\det\operatorname{Cov}(\mu_x)\bigr)^{1/(2n)}<\frac{B}{\sqrt{\delta}}.
$$

The supremum is pointwise. One may take $A$ from the averaged determinant bound and $B=e\sqrt A$.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Center of mass](../../../ulam-s-floating-body-problem/center-of-mass.md)
- [Polar Body](../../../symmetric-mahler-volume-bound/polar-body.md)
- [The normalized exponential density](../../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/exponential-tilting-of-a-measure/the-normalized-exponential-density.md)
- [Log-concave densities](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/thin-shell-conjecture/is-log-concave-density.md)
- [Covariance matrix](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)
- [Isotropic constant with supremum normalization](supremum-normalization-for-the-isotropic-constant.md)

## Proof depends on

- [Averaged covariance determinant on a symmetric tilt domain](averaged-covariance-determinant-on-a-symmetric-tilt-domain.md)
- [Uniform distribution on a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)
- [Jensen's inequality](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

The joint bounds at the selected tilt are derived here. The following reference is for context only.

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §2, (3), p. 3; §3, Lemmas 3.1–3.2, pp. 10–12; §4, proof of Theorem 1.1, (27)–(37), pp. 12–13 (author's pagination) (not read; unverified).
