# Averaged covariance determinant on a symmetric tilt domain

Let $n\ge 1$ be an integer and let $K\subseteq\mathbb R^n$ be a convex body of Lebesgue volume one and center of mass zero. Write $D=\operatorname{conv}(K\cup(-K))$ for the convex hull of $K$ and its reflection through the origin. Use the polar

$$
K'=D^\circ=\{x\in\mathbb R^n: |\langle x,y\rangle|\le 1\text{ for every }y\in K\}.
$$

For each $x\in\mathbb R^n$, let $\mu_x$ be the probability measure with Lebesgue density

$$
\frac{e^{\langle x,y\rangle}\mathbf 1_K(y)}{Z(x)},
\qquad Z(x)=\int_K e^{\langle x,y\rangle}\,dy.
$$

There is an absolute constant $A>0$ such that for every such $n,K$ and every $0<\delta<1$, the domain $U=\delta n K'$ satisfies

$$
\frac{1}{\operatorname{vol}(U)}\int_U\det\operatorname{Cov}(\mu_x)\,dx
<\left(\frac{A}{\delta}\right)^n.
$$

In particular, some $x\in U$ satisfies $\det\operatorname{Cov}(\mu_x)<(A/\delta)^n$.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Center of mass](../../../ulam-s-floating-body-problem/center-of-mass.md)
- [Polar Body](../../../symmetric-mahler-volume-bound/polar-body.md)
- [The normalized exponential density](../../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/exponential-tilting-of-a-measure/the-normalized-exponential-density.md)
- [Covariance matrix](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)

## Proof depends on

- [Uniform distribution on a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)
- [Real-valued log moment generating function](../../../../../../Probability/large-deviations/cram-r-s-theorem/log-mgfvec.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The integral of a function with values in a closed convex set lies in the set](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/integrals-stay-in-closed-convex-sets.md)
- [Integral of a derivative on an ordered interval](../../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Change of variables on an injective differentiable image](../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- The Rogers–Shephard inequality for the difference body: $\operatorname{vol}(K-K)\le\binom{2n}{n}\operatorname{vol}(K)$.
- The Bourgain–Milman inequality (reverse Santaló) for the [volume product of an origin-symmetric convex body](../../../symmetric-mahler-volume-bound/volume-product-at-the-origin.md): $\operatorname{vol}(D)\operatorname{vol}(D^\circ)\ge(c/n)^n$ for an absolute $c>0$.

## Sources

The averaged determinant bound and the choice of tilt are derived here. The following reference is for context only.

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §2, (3), p. 3; §3, Lemmas 3.1–3.2, pp. 10–12; §4, proof of Theorem 1.1, (27)–(37), pp. 12–13 (author's pagination) (not read; unverified).
