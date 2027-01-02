# Kirchhoff plate with four simply supported edges

Let $R=[0,a]\times[0,b]$ with $a,b>0$. For a homogeneous isotropic thin plate take constant thickness $h>0$, mass per unit volume $\rho>0$, Young's modulus $E>0$ and Poisson's ratio $-1<\nu<1/2$. Write $\mu=\rho h$ for mass per unit area and $D=Eh^3/(12(1-\nu^2))$ for flexural rigidity.

In the Kirchhoff model of free vibration the real transverse displacement $w(x,y,t)$ satisfies, in the interior of $R$ for all real times $t$,

$$
D\Delta^2 w+\mu w_{tt}=0,\qquad \Delta=\partial_x^2+\partial_y^2,\qquad \Delta^2=\Delta\circ\Delta.
$$

Simple support means zero displacement and zero normal bending moment on each edge at every time:

$$
\begin{aligned}
x=0,a &: \quad w=0,\qquad M_x=-D(w_{xx}+\nu w_{yy})=0,\\
y=0,b &: \quad w=0,\qquad M_y=-D(w_{yy}+\nu w_{xx})=0.
\end{aligned}
$$

A classical normal mode of angular frequency $\omega>0$ is a solution of this problem of the form $w(x,y,t)=W(x,y)\cos(\omega t)$, with real spatial profile $W\in C^4(R)$ not identically zero. This fixes the time phase. Spatial derivatives at an edge are continuous limits from the interior.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): subscripts denote differentiation in the indicated variable.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the two spatial coordinates use the Euclidean metric.
- [Continuous derivatives up to the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the convention for $C^4(R)$ and the moment traces.

## Proof depends on

None.

## Sources

- A. W. Leissa, [*Vibration of Plates*](https://ntrs.nasa.gov/citations/19700009156), NASA SP-160 (1969), p. 1, (1.1)–(1.5) for the equation, rigidity and cosine convention; §1.3.1, p. 4, (1.28)–(1.29) for the Laplacian and moments; §4.1, p. 44, (4.18) for the supports. Leissa's $\rho$ denotes mass per unit area, here $\mu$. The parameter bounds and classical regularity specify the setting here.
- T. H. G. Megson, [*Aircraft Structures for Engineering Students*](https://shop.elsevier.com/books/aircraft-structures-for-engineering-students/megson/978-0-08-096905-3), 5th ed., Butterworth-Heinemann (2012), ch. 7 (not read; unverified), for background on thin plate bending only.
