# Comparing isotropic constants of nearby bodies

There is an absolute constant $C>0$ such that for all integers $n\ge 1$, convex bodies $K,T\subseteq\mathbb R^n$ and reals $t\ge 1$,

$$
d(K,T)<1+\frac{t}{\sqrt n}\quad\Longrightarrow\quad L_T < CtL_K.
$$

Here $d$ is geometric distance up to translation and dilation. Neither body has to be in isotropic position, and there is no upper bound on $t$.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Geometric distance up to translation and dilation](geometric-distance-up-to-translation-and-dilation.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Proof depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md), for affine normalization and invariance of the isotropic constant.
- [Volume retained by fitting a nearby body inside an isotropic body](volume-inside-an-isotropic-body.md)
- [Second moment of a large subbody of an isotropic convex body](second-moment-of-a-large-subbody.md), for $1\le t\le\sqrt n$.
- [Paouris’s tail bound for isotropic convex bodies](paouris-tail-for-isotropic-bodies.md), for the outer radius estimate when $t\ge\sqrt n$.
- [Haar measure of a dilate](../../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md), for the volume of a copy scaled about a farthest point.
- [Uniform distribution on a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)
- [Uniform law of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-log-concave-law.md), for log-concavity.
- [Covariance matrix](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md), for the centered second moments.
- [Covariance matrices of log-concave laws are positive semidefinite](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix-pos-semidef.md)
- [AM–GM inequality for real positive semidefinite matrices](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-pow-trace-div-card.md), to bound the covariance determinant by the trace.

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §4, Theorem 4.1 (Paouris), p. 13, and Lemma 4.2, (38)–(42), p. 14; §2, (4) and (6), p. 4 (author's pagination) (not read; unverified).
- Mathlib 4.36.0, `MeasureTheory.Measure.addHaar_image_homothety`, for the volume of a homothetic copy.
