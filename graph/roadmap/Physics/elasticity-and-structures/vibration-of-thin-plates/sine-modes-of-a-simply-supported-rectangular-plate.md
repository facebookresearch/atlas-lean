# Sine modes of a simply supported rectangular plate

Consider the homogeneous isotropic Kirchhoff plate on $R=[0,a]\times[0,b]$ with all four edges simply supported. Let $a,b,h,\rho,E>0$ be its side lengths, thickness, mass per unit volume and Young's modulus, respectively, and let $-1<\nu<1/2$ be its Poisson's ratio. Set $D=Eh^3/(12(1-\nu^2))$.

For every pair of positive integers $m,n$ and every nonzero real amplitude $A$, a classical normal mode is

$$
w(x,y,t)=A S_{mn}(x,y)\cos(\omega_{mn}t),\qquad
S_{mn}(x,y)=\sin\left(\frac{m\pi x}{a}\right)\sin\left(\frac{n\pi y}{b}\right).
$$

Its angular frequency is

$$
\omega_{mn}=\pi^2\left(\frac{m^2}{a^2}+\frac{n^2}{b^2}\right)\sqrt{\frac{D}{\rho h}}.
$$

## Depends on

- [Kirchhoff plate with four simply supported edges](kirchhoff-plate-with-four-simply-supported-edges.md): the equation, boundary conditions and meaning of a normal mode.
- [Sine basis functions on $[0, 1]$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): the factors use $x/a$ and $y/b$ and omit the $\sqrt{2}$ normalization.

## Proof depends on

- [Smoothness of the Dirichlet sine eigenfunctions](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-cont-diff.md): regularity of the two spatial factors.
- [Dirichlet sine eigenfunctions are nonzero](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-ne-zero.md): nonvanishing at the rescaled pair of witness points.
- [Sine eigenfunctions vanish at the left endpoint](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-zero.md): the edges $x=0$ and $y=0$.
- [Sine eigenfunctions vanish at the right endpoint](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-one.md): the edges $x=a$ and $y=b$.
- [Second derivative of a Dirichlet sine eigenfunction](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): the pure second derivatives in the moments and in both applications of the Laplacian. The same identity on the real line applies to the time factor as a shifted sine.

## Sources

- A. W. Leissa, [*Vibration of Plates*](https://ntrs.nasa.gov/citations/19700009156), NASA SP-160 (1969), §4.1, p. 44, (4.18)–(4.20) for the supports, spatial modes and angular frequencies; p. 1, (1.1)–(1.5) for the time factor and the convention that the density in (4.20) is mass per unit area, here $\rho h$.
