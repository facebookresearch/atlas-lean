# Weighted coefficient criterion for a classical string wave

Let $c>0$ be the wave speed on a string of length one with both ends held fixed. Let $(a_n)_{n\ge1}$ and $(b_n)_{n\ge1}$ be real coefficients for displacement and velocity, respectively. Suppose that

$$
 \sum_{n=1}^{\infty} n^2|a_n|<\infty,
 \qquad \sum_{n=1}^{\infty} n|b_n|<\infty.
$$

Then the series

$$
 u(t,x)=\sum_{n=1}^{\infty}
 \left(a_n\cos(cn\pi t)+\frac{b_n}{cn\pi}\sin(cn\pi t)\right)\sin(n\pi x)
$$

defines a function of class $C^2$ on $\mathbb R\times[0,1]$. It satisfies $u_{tt}=c^2u_{xx}$ in the interior, with $u(t,0)=u(t,1)=0$ for every $t$. Its initial displacement and velocity are

$$
 u(0,x)=\sum_{n=1}^{\infty}a_n\sin(n\pi x),\qquad
 u_t(0,x)=\sum_{n=1}^{\infty}b_n\sin(n\pi x).
$$

The velocity coefficients need one fewer power of $n$ because their contribution to the displacement is divided by the angular frequency $cn\pi$. The conditions are sufficient, not a necessity assertion.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): every finite partial sum solves the equation and vanishes at the endpoints.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): after taking at most two derivatives in space and time combined, each term is bounded by a constant depending only on $c$ times $n^2|a_n|+n|b_n|$. Thus the partial sums and the corresponding derivative sums converge uniformly.
- [Interchange of limits and derivatives at interior points](../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): apply the derivative limit rule in each variable on compact intervals. The trigonometric modes are defined on both sides of each spatial endpoint, with the same bounds there.

## Expansion

Attach the criterion that a function on an open subset of the plane whose partial derivatives exist and are continuous is continuously differentiable, applied to the series and to its first partial derivatives to obtain joint $C^2$ regularity (Teschl, proof of Lemma 5.1, p. 143, where the remaining derivatives are treated like the first spatial one).

## Related topics

- [Sine-series representation of a fixed-end string displacement](fixed-end-string-sine-series.md): this representation gives the modal amplitudes from initial data; the weighted sums here justify two differentiations of the resulting series.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140 (AMS, 2012), author’s AMS-authorized preliminary version (preface April 2012), [§5.1, Lemma 5.1, (5.9)–(5.10), printed p. 142](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=153); [conclusion and proof, (5.11)–(5.15), printed p. 143](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=154).
