# Second moment of a large subbody of an isotropic convex body

There is an absolute constant $B>0$ such that for every integer $n\ge 1$, every real $t\ge 1$ and all convex bodies $S\subseteq K\subseteq\mathbb R^n$ with $K$ in isotropic position and $\operatorname{vol}_n(S)\ge e^{-t\sqrt n}$,

$$
\frac{1}{\operatorname{vol}_n(S)}\int_S \|x\|_2^2\,dx\le B t^2 n L_K^2.
$$

The integral uses Lebesgue measure and the Euclidean norm. The origin is the barycenter of $K$, not necessarily that of $S$. The scale $L_K$ is the isotropic constant of the containing body.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Proof depends on

- [Paouris’s tail bound for isotropic convex bodies](paouris-tail-for-isotropic-bodies.md)
- [The integral from upper level sets](../../../../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md), applied to the squared norm on $S$.

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §4, Theorem 4.1 (Paouris), p. 13, and Lemma 4.2, (38)–(42), p. 14 (author's pagination) (not read; unverified).
- Mathlib 4.36.0, `MeasureTheory.lintegral_eq_lintegral_meas_lt`, for integration using strict upper level sets.
