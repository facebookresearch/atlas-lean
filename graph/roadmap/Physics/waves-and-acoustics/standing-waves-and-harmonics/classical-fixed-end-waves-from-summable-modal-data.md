# Classical fixed-end waves from summable modal data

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

These are sufficient conditions on the two sequences; no converse is asserted.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): for the finite partial sums.
- [Joint regularity of a series with summable derivative bounds](../../../Analysis/calculus-in-normed-spaces/smooth-maps/joint-regularity-of-a-series-with-summable-derivative-bounds.md): with $N=2$ and both time and position as input variables.
- [Iterated derivatives of a series with summable derivative bounds](../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-of-a-series-with-summable-derivative-bounds.md): for the first and second derivatives in the equation and the initial velocity.
- [Partial derivative as a Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md): for the time derivative in the initial velocity, of the sum and of each mode.
- [Mixed partial derivatives via the second Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-partial-deriv-eq-fderiv-fd.md): for the two second derivatives in the equation, of the sum and of each mode.

## Informally uses

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): for uniform convergence of the modes and their partial derivatives through order two.
- [Interchange of limits and derivatives at interior points](../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): for termwise differentiation along coordinate lines.

## Related topics

- [Sine-series representation of a fixed-end string displacement](fixed-end-string-sine-series.md): for computing the coefficients from initial profiles.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=152), Graduate Studies in Mathematics 140 (AMS, 2012), author’s AMS-authorized preliminary version (preface April 2012), §5.1, (5.1), p. 141, for the fixed-end model; (5.9) and Lemma 5.1, (5.10)–(5.11), pp. 142–143, for the modes, joint regularity, equation and boundary values; [(5.12)–(5.15), p. 143](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=154), for the initial traces and the velocity normalization.
