# Tangent turning number of an immersed loop

Let $c:[a,b]\to\mathbb R^2$ be $C^2$ with $a<b$, nowhere-zero velocity, $c(a)=c(b)$ and $c'(a)=c'(b)$ (one-sided derivatives at the endpoints). Its velocity travels around a closed path in the punctured plane. Counting turns of **that path** about zero measures rotation of the tangent, even when $c$ crosses itself. It requires neither a point inside $c$ nor a choice of positive orientation for the traversal. The plane has its usual counterclockwise orientation.

## Depends on


- [Signed bending at arbitrary speed](bending-at-arbitrary-speed.md)
- [Oriented planar determinant](det2.md)
- [Euclidean plane for the Umlaufsatz](plane.md)
- [Velocity of a plane curve](velocity.md)

## The velocity path

Use the ordinary [winding of a closed complex path](https://github.com/facebookresearch/atlas-lean/blob/23beee75d2793dfdd5dcd2abd4d1efca1ed448ba/MathlibExt/Analysis/Complex/WindingNumber.lean#L26-L38) about zero, identifying the oriented plane with $\mathbb C$. The angle lift for a path avoiding zero (Sjamaar, Theorem 4.13 below) applies to $c'$, not to $c$. Normalisation does not change the angle. In coordinates the angle form is $(x\,dy-y\,dx)/(x^2+y^2)$; its pullback along $c'$ gives the time turning rate. Integrating that rate gives the change of the lifted angle by the [fundamental theorem of calculus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1137-L1144).

## Expansion

- Define $n(c)$ as the ordinary winding of the closed velocity path $c'$ about zero. Identify it with $(\theta(b)-\theta(a))/(2\pi)$ for a continuous angle $\theta$ of $c'/\lVert c'\rVert$. The matched endpoint velocities give equal endpoint directions, so the difference belongs to $2\pi\mathbb Z$. Any two continuous lifts differ by a constant in $2\pi\mathbb Z$, since their difference is continuous and takes values in that discrete set.
- Apply the [path-lift theorem](angle-lift-along-nonvanishing-path.md) to $p=c'$ and evaluate the [angle form](punctured-plane-angle-form.md). For increasing $t$, this gives

$$2\pi n(c)=\int_a^b\frac{\det(c'(t),c''(t))}{\lVert c'(t)\rVert^2}\,dt=\int_a^b k(t)\lVert c'(t)\rVert\,dt.$$

The speed is squared in the time integrand. In the [arbitrary-speed curvature formula](bending-at-arbitrary-speed.md), the denominator is cubed; multiplying by the speed gives the time integrand.
- For the reversed parametrization $t\mapsto c(a+b-t)$, the velocity is $-c'(a+b-t)$. Its angle lift $\theta(a+b-t)+\pi$ has the opposite endpoint increment, so reversal negates $n(c)$.
- On $[0,2\pi]$, the figure eight $c(t)=(\sin t,\sin 2t)$ has turning number zero. The two components of its velocity $(\cos t,2\cos 2t)$ do not vanish together, and the velocity is unchanged by $t\mapsto 2\pi-t$, so the second half retraces the first in reverse.
- On the same interval, the complex loop $z(t)=e^{it}+e^{2it}$ has turning number two. Its nonzero, endpoint-matched velocity is $ie^{it}(1+2e^{it})$. The first factor turns once counterclockwise, and the second goes once counterclockwise around a circle containing zero in its interior; their angle increments add. At $t=2\pi/3$ and $t=4\pi/3$ the positions coincide at $-1$, but the planar velocities are $(\sqrt{3}/2,-3/2)$ and $(-\sqrt{3}/2,-3/2)$, so this is a crossing rather than a circle traversed twice.
- On $[0,2\pi]$, the translated circle $c(t)=(2+\cos t,\sin t)$ has tangent lift $t+\pi/2$ and hence $n(c)=1$. Its position winding about zero is zero: the position stays in the right half-plane, where a single-valued angle takes the same value at the two endpoints.

For a positively oriented simple unit-speed curve with the specified period and a supplied differentiable tangent angle, [Hopf’s Umlaufsatz](hopf-umlaufsatz.md) gives total signed turning $+2\pi$. Integrality alone does not give that value for an immersed loop.

## Proof depends on

- [Angle form on the punctured plane](punctured-plane-angle-form.md)
- [Angle lift along a nonvanishing planar path](angle-lift-along-nonvanishing-path.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*, M1 2025–26, §8.1.1, proof of Proposition 8.1, p. 301](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=301). The circle covering lifts a unit tangent on an interval with its regularity, uniquely up to a constant in $2\pi\mathbb Z$. Here $c'/\lVert c'\rVert$ is $C^1$. [CC2 2026, Exercise 3, p. 469](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=469) uses the degree of this unit tangent for a smooth immersion; the explicit examples above are computed from their parametrisations.

- Reyer Sjamaar, [*Manifolds and Differential Forms*, revised 2017, Ch. 4, Exercise 4.14(i–iii), pp. 60–61](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=66), for turning of the derived path, reversal and comparison with position winding. [Theorem 4.13 and Corollary 4.14, pp. 56–57](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=62) give the angle-form calculation along a nonvanishing path. For a $C^1$ velocity the same calculation uses only its first derivative.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, v7, §6C, pp. 57–59](https://arxiv.org/pdf/2012.11814v7#page=57), for the unit-speed angle increment, its simple-curve specialisation and examples of other signed totals (Exercise 6.6).
