# Mean occupation time of a frequency band

Let $X$ start at $p\in(a,b)$ under the [occupation formula's hypotheses](occupation-integral-before-exit.md):
a regular diffusion without interior killing, with continuous drift and
continuous positive infinitesimal variance in the interior, finite scale
limits and both endpoints accessible. Stop at the first exit $T^*$ from
$(a,b)$. For a band $B$ set

$$A_B=\int_0^{T^*}\mathbf 1_B(X_t)\,dt.$$

For $a<c\le d<b$, whether $B=(c,d)$ or $B=[c,d]$,

$$\mathbb E_p A_B=\int_c^d G_{a,b}(p,\xi)\,d\xi<\infty.$$

In particular the closed band with $c=d=y$ has $\mathbb E_p A_{\{y\}}=0$,
even for $p=y$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Scale and first exit from an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Proof depends on

- [Occupation integral before exit from an interval](occupation-integral-before-exit.md)
- [Accessible endpoints give almost sure exit with finite mean exit time](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/finite-accessibility-integrals-at-both-endpoints.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

- Mean occupation of an open band $(c,d)$.
- Mean occupation of a closed band $[c,d]$ with $c<d$.
- Zero expected occupation of a singleton, even at the starting point.

## Sources

The mean occupation formula is derived here for every band, open or closed,
including the singleton case. Ewens is cited for the sojourn-density convention.

Source: [W. J. Ewens, *Mathematical Population Genetics I. Theoretical Introduction* (2nd ed., Chapter 4)][ewens2004population] (not read; unverified).

[ewens2004population]: https://search.worldcat.org/search?q=Ewens+Mathematical+Population+Genetics+I+Theoretical+Introduction+2004
