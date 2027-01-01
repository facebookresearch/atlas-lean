# Conditional GFF law along chordal SLE4

Use the Dirichlet normalization $\frac{1}{2\pi}\int\nabla f\cdot\nabla g$ and let $\lambda=\pi/2$. Let $h_0$ be a zero-boundary Gaussian free field on $\mathbb H$ and let

$$
m_0(z)=\lambda\left(1-\frac{2}{\pi}\arg z\right),\qquad h=h_0+m_0.
$$

There is a coupling of $h$ with chordal $\mathrm{SLE}_4$ from $0$ to $\infty$, parametrized by half-plane capacity $2t$. Let $W_t$ be its driver, $g_t$ its Loewner map, and $H_t$ the domain after removing the hull. For every almost surely finite stopping time $T$ of the driver, condition on the stopped driving process through $T$. The conditional law of the restriction of $h$ to $H_T$ is that of a zero-boundary GFF on $H_T$ plus the harmonic function

$$
m_T(z)=\lambda\left(1-\frac{2}{\pi}\arg(g_T(z)-W_T)\right).
$$

Its boundary values are $-\lambda$ on the negative real axis and the left side of the slit, and $+\lambda$ on the positive real axis and the right side. For each such $T$, the trace segment $\gamma([0,T])$ is a [local set](continuum-gff-local-sets.md) of $h$. The conditional statement concerns a random distribution on the remaining domain, and does not use pointwise values of $h$ on the curve.

## Depends on

- [Continuum zero-boundary Gaussian free field](../../random-fields/gaussian-free-field/continuum-gaussian-free-field.md).
- [Local sets of the continuum Gaussian free field](continuum-gff-local-sets.md).
- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md).
- [Phase transitions of chordal SLE](sle-phase-transitions-at-four-and-eight.md), for the simple slit at $\kappa=4$.

## Proof depends on

- [Conformal invariance of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-conformal-invariance.md).
- [Domain Markov property of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-domain-markov-property.md).
- [Harmonic-mean covariance along chordal SLE4](sle4-harmonic-mean-covariance.md).

## Proof

First sample the chordal curve. In each component of the complement of the whole curve, add a conditionally independent zero-boundary GFF to the limiting harmonic mean. Testing the sum against a smooth compactly supported function splits the desired Gaussian variance into the decrease of Green covariance along the curve and the residual covariance in the remaining components. Lemma 2.7 gives the Gaussian law with the prescribed boundary data and the same argument after stopping the driver; the remaining field then has mean $m_T$ and zero-boundary GFF fluctuations. The resulting stopped segment is local by Lemma 3.12. In the source normalization $\int\nabla f\cdot\nabla g$, the boundary magnitude is $\sqrt{\pi/8}$; the field rescaling by $\sqrt{2\pi}$ gives $\pi/2$ here.

## Sources

- O. Schramm and S. Sheffield, [*A contour line of the continuum Gaussian free field*](https://doi.org/10.1007/s00440-012-0449-9), *Probability Theory and Related Fields* 157 (2013), 47–80. [Author manuscript](https://arxiv.org/abs/1008.2447v1), §1.4, equation (1.3) and Theorem 1.3 for the conformal Markov property, §2.2, Lemma 2.7 for construction and conditioning at stopping times, and §3.3, Lemma 3.12 for locality.
