# Least buckling load of a clamped-free column

Consider a straight, uniform Euler column of length $L>0$ and constant bending stiffness $EI>0$, clamped at $x=0$ and free at $x=L$. Let $P\ge 0$ be the axial compressive end load. Neglect axial strain at bifurcation.

The admissible transverse deflections form the real space

$$
V=\{w\in H^2(0,L):w(0)=w'(0)=0\}.
$$

Here $w,w',w''$ are square integrable and primes denote weak derivatives. For $w$ and $w'$ use the absolutely continuous representatives on $[0,L]$, including their endpoint values. The trial space $V$ imposes no condition at $L$.

The second variation of the potential energy in this model is the quadratic form

$$
\delta^2\Pi(w)=\int_0^L\big(EI\,w''(x)^2-P\,w'(x)^2\big)\,dx.
$$

It is positive for every nonzero $w\in V$ if and only if

$$
P<P_{\mathrm{cr}}=\frac{\pi^2 EI}{4L^2}.
$$

At $P=P_{\mathrm{cr}}$ the sharp inequality is

$$
\int_0^L w''(x)^2\,dx\ge\frac{\pi^2}{4L^2}\int_0^L w'(x)^2\,dx\qquad(w\in V).
$$

Equality, that is, $\delta^2\Pi(w)=0$ at this load, holds exactly for

$$
w(x)=c\left(1-\cos\!\left(\frac{\pi x}{2L}\right)\right)\qquad(0\le x\le L),\quad c\in\mathbb R.
$$

## Depends on

- [Sobolev class](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^2=W^{2,2}$.
- [Weak derivative of a given order](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolute continuity on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Endpoint limits of interval Sobolev derivatives](../../../Analysis/function-spaces/sobolev-embedding-theorem/endpoint-traces-of-interval-sobolev-derivatives/finite-and-infinite-endpoint-limits-of-sobolev-derivatives.md): orders zero and one at the clamp.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Clamped-free buckling mode](column-buckling-explicit-eigenpairs-and-the-pinn/clamped-free-mode.md)

## Proof depends on

- [Nikodym's characterization by absolute continuity on coordinate lines](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md): agreement of ordinary and weak derivatives almost everywhere.
- [Interval Sobolev membership from an absolutely continuous representative](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/interval-sobolev-membership-from-a-locally-absolutely-continuous-representative.md)
- [Wirtinger's inequality with one fixed endpoint](wirtinger-inequality-with-one-fixed-endpoint.md): the bound for the slope $w'$ and the equality test for continuously differentiable slopes.
- [Euler equation for a maximizing primitive](euler-equation-for-a-maximizing-primitive.md): the equality condition on $w''$ after normalization when $\|w''\|_2>0$. It requires no continuity of $w''$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Clamped-free Euler column eigenpair](column-buckling-explicit-eigenpairs-and-the-pinn/clamped-free-eigenpair.md)
- [Slope of the clamped-free buckling mode](column-buckling-explicit-eigenpairs-and-the-pinn/deriv-clamped-free-mode.md)
- [Curvature of the clamped-free buckling mode](column-buckling-explicit-eigenpairs-and-the-pinn/iterated-deriv-two-clamped-free-mode.md)
- [Tip value of the clamped-free buckling mode](column-buckling-explicit-eigenpairs-and-the-pinn/clamped-free-mode-tip.md)

## Sources

- Steven J. Cox and Michael L. Overton, [*On the optimal design of columns against buckling*](https://cs.nyu.edu/~overton/papers/pdffiles/strongestcolumn.pdf), *SIAM Journal on Mathematical Analysis* 23 (1992), §1, p. 287, energy and (1.1); §5, pp. 303–304, (5.1)–(5.4) and Lemma 5.1(a). Their unit-length formulation gives the $H^2$ trial space $V_{2,0}$, the least Rayleigh quotient and simplicity for the clamped-free column.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=107), 2nd ed., AMS, 2014, §2.7, p. 95, (2.117)–(2.121) and Lemma 2.31, for the interval representatives and endpoint convention.
- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58), Aalto University, 2026, §2.6, Theorems 2.34 and 2.36 and Remark 2.37(2), pp. 55–56, for primitives and the identification of ordinary and weak derivatives.
- Mathlib, [one-sided differentiation of an interval integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L864-L870) (`intervalIntegral.integral_hasDerivWithinAt_right`) and [vanishing of the integral of a nonnegative function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1290-L1293) (`intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae`).
- J. S. Arora, [*Energy Principles in Structural Mechanics*](https://user.engineering.uiowa.edu/~jsarora/COURSES/53-244Energy/Lecture27.pdf#page=3), University of Iowa, 2005, Lecture 27, §6-4, pp. 127–128, for the second-variation criterion and the displacements giving equality at the critical load.
- Eric Raymond Johnson, [*Aerospace Structures*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/644726c5-4765-4edf-b14b-db521f435869/content#page=7), Virginia Tech Publishing, 2022, §11.1, Example 11.1, pp. 321–323, (a)–(g), (k)–(m) and Fig. 11.5, for the clamped-free modes and the Euler load with axial strain neglected.
- Anton Selivanov and Emilia Fridman, [*An improved time-delay implementation of derivative-dependent feedback*](https://eprints.whiterose.ac.uk/id/eprint/153373/1/StabDelay.pdf#page=3), *Automatica* 98 (2018), accepted manuscript, Lemma 1, p. 2, for the one-endpoint bound with $u=w'$, $a=0$, $b=L$, $W=(1)$ and $\alpha=0$.
- David W. Boyd, [*Best constants in a class of integral inequalities*](https://msp.org/pjm/1969/30-2/pjm-v30-n2-p03-p.pdf#page=3), *Pacific Journal of Mathematics* 30 (1969), Theorem 1, problem (P) and the equality clause of (5), pp. 368–369, and Lemma 2(b), (19), p. 371, for extremals of integration on $(0,L)$ with unit weights, $p=r=2$ and $q=0$.
