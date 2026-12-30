# Taylor profile of a weak thermoviscous shock

Consider the far field of an outgoing plane wave in a calorically perfect gas. Neglect thermal boundary effects. Use the dimensionless Burgers approximation with weak nonlinearity, where heat conduction and viscosity both contribute to diffusion. For scaled particle velocity $u$, phase coordinate $x\in\mathbb R$ and evolution variable $t>0$, the model is

$$
u_t+uu_x=\varepsilon u_{xx},
$$

with a small constant diffusion parameter $\varepsilon>0$.

Fix a parameter $T>8$ and set the wave height $h=\sqrt{8/T}$. For a travelling wave write $u(x,t)=W(X)$, where $X=(x-ht/2)/\varepsilon$. Seek $W\in C^2(\mathbb R)$ with $0<W<h$ and

$$
W''+(h/2-W)W'=0,\qquad \lim_{X\to-\infty}W(X)=h,\qquad \lim_{X\to+\infty}W(X)=0,
$$

where primes denote derivatives in $X$. The solutions of this boundary-value problem are exactly the translates

$$
W(X)=\frac h2\left[1-\tanh\left(\frac{h(X-A)}4\right)\right],\qquad A\in\mathbb R.
$$

## Depends on

- [Burgers flux](../../../fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [The hyperbolic tangent at half the argument](../../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/tanh-half-eq.md)
- [The hyperbolic tangent is smooth](../../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/cont-diff-tanh.md)
- [Derivative of the hyperbolic tangent](../../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Zero derivative within a closed interval gives a constant function](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Remarks

The source's claims beyond the statement above. For this profile Aljabali computes the distance in $x$ between the levels $0.9h$ and $0.1h$ as $8\varepsilon\operatorname{arctanh}(0.8)/h$ (§2.3.3, pp. 99–100, (2.3.39)). Lamb reports two different air examples: with conduction alone and a pressure ratio of $1.4$, the middle 80% of the pressure change spans $2.7\times10^{-5}$ cm (Art. 284, pp. 488–489, example after (23)); with viscosity alone and a twofold compression in density, he obtains $1.94\times10^{-5}$ cm for the middle 80% of the specific-volume change (Art. 360a, p. 651, (11)–(12) and the calculation below).

## Sources

- E. Aljabali, [*Nonlinear Acoustic Wave Propagation with Diffusion and Relaxation*](https://ueaeprints.uea.ac.uk/id/eprint/74336/1/2020AljabaliEPhD.pdf), PhD thesis, University of East Anglia (2020), §2.3.2, (2.3.1)–(2.3.2), p. 77; §2.3.3, the profile equation after (2.3.27), integration and (2.3.28), pp. 91–93, and (2.3.39), pp. 99–100. Here $T$ is held fixed in the profile equation, so $h$ and the translation are constants. This page uses a frame moving at the fixed speed $h/2$. The result is exact for the profile equation only, not a convergence statement for initial data.
- J. Schofield, [*Nonlinear Acoustics and an Inverse Scattering Problem*](https://ueaeprints.uea.ac.uk/id/eprint/59382/1/PhD_thesis_schofield.pdf), PhD thesis, University of East Anglia (2016), §3.1, (3.1)–(3.14), pp. 27–30, and §10.2.7, (10.12), p. 119. The model is the outgoing far-field approximation with no thermal boundary effects, plane case $j=0$; the scaled phase and propagation variables are written $x,t$ here.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 284, (18)–(23) and numerical example, pp. 488–489; Art. 360a, (1)–(3), (11)–(12) and numerical example, pp. 650–651. These are separate steady models, not the combined diffusion calculation.
