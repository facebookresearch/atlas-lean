# Paouris’s tail bound for isotropic convex bodies

There is an absolute constant $A>0$ with the following property. Let $n\ge 1$ be an integer and let $K\subseteq\mathbb R^n$ be a convex body in isotropic position: it has volume one, barycenter zero and covariance matrix $L_K^2 I_n$ for its uniform law. For every real $u\ge 1$,

$$
\operatorname{vol}_n\{x\in K:\|x\|_2>A u\sqrt n\,L_K\}\le e^{-u\sqrt n}.
$$

Here $\|\cdot\|_2$ is the Euclidean norm and $\operatorname{vol}_n$ is Lebesgue volume.

## Depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)
- [Uniform distribution on a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)

## Proof depends on

- [Uniform law of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-log-concave-law.md), for log-concavity.

## Expansion

Separate the high-moment estimate for the Euclidean norm under the uniform law from the passage to the tail by Markov’s inequality. Specify the range of moment orders needed for all $u\ge 1$.

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §4, Theorem 4.1 (Paouris), p. 13 (author's pagination) (not read; unverified).
- Mathlib 4.36.0, `MeasureTheory.meas_ge_le_lintegral_div`, for Markov’s inequality.
