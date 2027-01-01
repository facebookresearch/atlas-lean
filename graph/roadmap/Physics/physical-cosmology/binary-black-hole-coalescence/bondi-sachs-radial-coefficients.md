# First-order radial coefficients of the Bondi–Sachs metric

Use Bondi–Sachs coordinates near future null infinity: $u$ labels outgoing null hypersurfaces, $x^1,x^2$ are local angular coordinates on their spherical cuts, and $r>0$ is the areal radius, so a cut of constant $u,r$ has area $4\pi r^2$. Set $\rho=1/r$, with future null infinity at $\rho=0$. Write the line element as

$$
ds^2=\rho^{-2}\left[-e^{2\beta}(\rho^2+\rho W_c)\,du^2+2e^{2\beta}\,du\,d\rho+h_{AB}(dx^A-U^Adu)(dx^B-U^Bdu)\right].
$$

Repeated angular indices are summed from $1$ to $2$. Here $h_{AB}$ is a positive-definite angular metric with the same determinant as the round unit-sphere metric $q_{AB}$ in the chosen coordinates, $\beta$ and $W_c$ are real scalars, and $U^A$ is the angular shift. Choose a local complex vector $q^A(x)$ whose real and imaginary parts, in this order, give the outward orientation of the sphere, with $q_{AB}q^Aq^B=0$ and $q_{AB}q^A\overline{q^B}=2$. Put $q_A=q_{AB}q^B$, $J=h_{AB}q^Aq^B/2$, and $U=U^Aq_A$. For each field $F$ in $\{J,\beta,U,W_c\}$ that extends smoothly to $\rho=0$, its zeroth and first radial coefficients are $F_{(0)}=F|_{\rho=0}$ and $F_{(1)}=\partial_\rho F|_{\rho=0}$, with $u$ and the angles held fixed. Thus $F=F_{(0)}+\rho F_{(1)}+O(\rho^2)$ as $\rho\to0^+$.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. T. Bishop and L. Rezzolla, "Extraction of gravitational waves in numerical relativity", Living Reviews in Relativity 19 (2016), 2, doi:10.1007/s41114-016-0001-9, arXiv:1606.02532v2, §6.1, Eqs. (250)–(251), (260)–(262), and the radial expansion immediately before Eq. (263).
