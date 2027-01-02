# Sparse moment cones as linear images of the consecutive moment cone

For a finite set $C$ of natural numbers, the [moment cone](moment-cone.md) $M(C)\subseteq\mathbb R^C$ is the closure of the set of moment vectors $\big(\int_{[0,1]}x^a\,d\mu\big)_{a\in C}$ of the nonnegative Borel measures $\mu$ on $[0,1]$ for which these integrals are finite. Let $A$ be a nonempty finite set of natural numbers, with least element $\ell$ and greatest element $d$. Let $M^{\uparrow}(A)$ and $M^{\downarrow}(A)$ be the [closures of the sets of moment vectors](monotone-moments.md) $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of the nonnegative nondecreasing, respectively nonincreasing, functions $f\colon[0,1]\to\mathbb R$.

Define [linear maps](moment-projection.md) $\pi,\pi^{\uparrow},\pi^{\downarrow}\colon\mathbb R^{d+1}\to\mathbb R^A$ on $m=(m_0,m_1,\dots,m_d)$ by

$$
\pi(m)_a=m_{a-\ell},\qquad
\pi^{\uparrow}(m)_a=\frac{m_0+m_1+\dots+m_a}{a+1},\qquad
\pi^{\downarrow}(m)_a=\frac{m_{a-\ell}}{a+1}
\qquad(a\in A).
$$

Then

$$
M(A)=\pi\big(M(\{0,\dots,d\})\big),\qquad
M^{\uparrow}(A)=\pi^{\uparrow}\big(M(\{0,\dots,d\})\big),\qquad
M^{\downarrow}(A)=\pi^{\downarrow}\big(M(\{0,\dots,d\})\big).
$$

The right-hand sides are the images themselves, not their closures. By the [Hankel criterion](hankel-criterion-for-consecutive-moments.md), $M(\{0,1,\dots,d\})$ is a spectrahedron, so membership in each of the three cones is a semidefinite feasibility problem.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Corollary 4.2, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
