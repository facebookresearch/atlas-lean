# Local Fourier inversion with self-dual measure

Let $v$ be a place of a number field $K$, and let $\psi_v$ be the standard additive character
of $F=K_v$ obtained by trace to $\mathbb R$ or $\mathbb Q_p$. Write $\mathcal S(F)$ for
the complex Schwartz–Bruhat functions: at an infinite place these are smooth functions on
$\mathbb R$ or $\mathbb C\cong\mathbb R^2$ whose derivatives of all orders (including order
zero) decay faster than every inverse power of the norm; at a finite place they are the
locally constant functions of compact support.

For the [normalized local measure](local-additive-measures.md) $dx_v$ the transform

$$
\widehat f(y)=\int_F f(x)\psi_v(xy)\,dx_v
$$

maps $\mathcal S(F)$ into itself and satisfies $\widehat{\widehat f}(x)=f(-x)$ for all
$f\in\mathcal S(F)$ and all $x\in F$. This inversion identity characterizes $dx_v$ among
regular additive Haar measures, with the same measure used for both transforms.

## Depends on

- [Standard local characters](standard-local-characters.md), including the trace at a complex place.
- [Normalized local measures](local-additive-measures.md).
- [Schwartz functions](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), in real dimension one or two.
- [Nonarchimedean test functions](../../../zeta-l-functions/tate-local/is-schwartz-bruhat.md).
- [Local Fourier transform](../../../zeta-l-functions/tate-local/tate-fourier.md), with the character evaluated at $xy$, not $-xy$.

## Proof depends on

- [Euclidean Fourier inversion](../../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md), with the real bilinear form $(x,y)\mapsto 2\operatorname{Re}(xy)$ at a complex place.
- [Trace criterion](../../../../RingTheory/ramification/different-and-discriminant-ideals/map-trace-le-span-singleton-iff.md), for annihilators of fractional ideals at a finite place.
- [Uniqueness up to scale of regular Haar measures](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md).

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §4.4, Definitions 4.6 and 4.7 and Proposition 4.8 (not read; unverified).
- Mathlib, `SchwartzMap.instFourierTransform` and `SchwartzMap.instFourierPair` in `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`, for the Euclidean transform on Schwartz functions.
