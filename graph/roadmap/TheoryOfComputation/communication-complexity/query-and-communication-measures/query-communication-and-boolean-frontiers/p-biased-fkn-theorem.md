# $p$-biased Friedgut–Kalai–Naor theorem

Fix $0 < p < 1$. Let $f : \mathcal{P}([n]) \to \{-1, 1\}$ be Boolean and let $\varepsilon = \|f^{>1}\|_2^2$ be its [weight on biased Walsh products of size greater than $1$](p-biased-low-degree-truncation-degree-and-linearity.md), and suppose $\varepsilon > 0$. Then $f$ is a $((1 + o(1))\varepsilon, 1)$-[junta](p-biased-juntas.md): some Boolean dictatorship $g$ has $\Pr_{x \sim \mu^n_p}[f(x) \ne g(x)] < (1 + o(1))\varepsilon$, where $o(1)$ tends to $0$ as $\varepsilon \to 0$.

## Remarks

Kindler (Chapter 12) describes the degree-one case as the starting point for the biased and higher-degree arguments. See E. Friedgut, G. Kalai and A. Naor, "Boolean functions whose Fourier transform is concentrated on the first two levels", *Advances in Applied Mathematics* 29 (2002), 427–437, the [FKN theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/fkn-theorem.md).

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)
- [Juntas and approximate juntas under the $p$-biased measure](p-biased-juntas.md)

## Proof depends on

- [Linear functions close to Boolean are close to dictatorships](linear-functions-close-to-boolean-are-close-to-dictatorships.md)
- [Small variation off a set gives a nearby function of that set](small-variation-off-a-set-gives-a-nearby-function-of-that-set.md)

## Background

- [FKN theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/fkn-theorem.md): a related level-one variant, excluding the constant coefficient and comparing only with signed coordinates.
- [First-two-level concentration gives a Boolean one-junta](../../../../Combinatorics/boolean-functions/fourier-coefficients-degree-and-correlation-immunity/one-junta-from-low-levels.md): the uniform $O(\delta)$ estimate, allowing constant signs as well as signed coordinates.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Corollary 15.2 and its proof (Chapter 15), applying Theorem 15.1 to $f^{\le 1}$ and then Proposition 13.8; the source states the bound with "$<$", which needs $\varepsilon > 0$.
