# Euler–Lagrange equation for a Choquard minimizer

Let $N>0$ be real and let $u\in H^1(\mathbb R^3;\mathbb C)$ minimize the
Choquard energy at $\|u\|_2^2=N$. Suppose $u$ is symmetric decreasing, meaning
that it has a nonnegative representative non-increasing in the distance from
the origin. Write

$$
 V_u(x)=\int_{\mathbb R^3}\frac{|u(y)|^2}{|x-y|}\,dy.
$$

There is a real $\lambda>0$ such that

$$
 -\Delta u-2 V_u u=-\lambda u
$$

in the weak sense: for every smooth compactly supported real test function
$\eta$ on $\mathbb R^3$,

$$
 \int_{\mathbb R^3}\nabla u\cdot\nabla\eta\,dx
 -2\int_{\mathbb R^3} V_u u\eta\,dx
 =-\lambda\int_{\mathbb R^3} u\eta\,dx.
$$

Here $\Delta$ is the sum of the three second partial derivatives, the gradient
of $u$ is weak, and all integrals use Lebesgue measure.

## Depends on

- [Choquard energy at fixed mass](choquard-energy.md)
- [Radial functions](../../../Analysis/function-spaces/radial-sobolev-embedding/is-radial.md)
- [Euclidean Riesz potential](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/euclidean-riesz-potential.md): $V_u=I_2(|u|^2)$.
- [Test function on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Hardy–Littlewood–Sobolev inequality for the Newton kernel](newton-kernel-hardy-littlewood-sobolev.md): bound the mixed terms in the variation of the interaction.
- [Fubini's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchange the two copies of the density in the first variation.
- [Attainment of the Choquard infimum](choquard-attainment.md): the strict negativity of $e(N)$ gives the sign of the multiplier.

## Expansion

Source check: verify the sign of the multiplier and the coefficient of the potential in the weak equation.

## Sources

- E. Lenzmann, *Uniqueness of ground states for pseudorelativistic Hartree equations*, Analysis & PDE 2 (2009), §3, (3.4)–(3.5), Proposition 1 and Remark 2, with $2m=1$ and wave function $\sqrt{2}\,u$ (not read; unverified).
