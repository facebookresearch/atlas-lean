# Green density on a stopping interval

Let $a<b$ be real. Consider a regular one-dimensional diffusion on $(a,b)$
with no interior killing and generator $Lf=\mu f'+\tfrac12\sigma^2 f''$,
where $\mu$ and $\sigma^2$ are continuous and $\sigma^2>0$ in the interior.
Let $S$ be an increasing scale function with $S'>0$
and finite one-sided limits $S(a),S(b)$. Write $m(\xi)=2/(\sigma^2(\xi)S'(\xi))$
for the speed density.

For $p,\xi\in(a,b)$ let $K_{a,b}$ denote the Green kernel in the
[occupation identity](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md),
written there as $G$ relative to the speed measure $m(\xi)\,d\xi$:

$$K_{a,b}(p,\xi)=
\frac{(S(\min\{p,\xi\})-S(a))(S(b)-S(\max\{p,\xi\}))}{S(b)-S(a)}.$$

The Green density relative to Lebesgue measure is
$G_{a,b}(p,\xi)=K_{a,b}(p,\xi)m(\xi)$, including at $\xi=p$.
The endpoints in this definition are the stopping levels, not necessarily
$0$ and $1$ as in the [unit-interval formula](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function.md).

## Depends on

- [Scale function and exit probabilities on an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)
- [Speed density of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md), for the kernel $K_{a,b}$ and the speed measure.
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md), for the passage from the speed measure to Lebesgue measure.

## Expansion

- Check the Green density on a general stopping interval against a source, including the endpoint hypotheses and the pointwise convention on the diagonal.

## Sources

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
