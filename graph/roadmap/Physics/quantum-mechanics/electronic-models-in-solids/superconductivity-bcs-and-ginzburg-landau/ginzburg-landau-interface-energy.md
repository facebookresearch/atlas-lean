# Sign of the Ginzburg–Landau planar interface energy

Take the Ginzburg–Landau coefficients $\alpha<0$, $\beta>0$, effective mass
$m^*>0$, charge $q^*\ne 0$, reduced Planck constant $\hbar>0$ and vacuum
permeability $\mu_0>0$. Let $\kappa_{\mathrm{GL}}=\lambda_{\mathrm{GL}}/\xi_{\mathrm{GL}}$
be the ratio of penetration depth to coherence length. Apply the thermodynamic
critical field $B_c=\sqrt{\mu_0\alpha^2/\beta}$ in the $z$-direction, parallel
to the interface.

For a planar wall normal to the $x$-axis, take the order parameter $\psi(x)$,
vector potential $(0,A(x),0)$ and magnetic field $(0,0,B(x))$ with $B=A'$.
The normal and Meissner limits are respectively

$$
\begin{aligned}
(|\psi|,B)&\longrightarrow(0,B_c) && (x\to-\infty),\\
(|\psi|,B)&\longrightarrow(\sqrt{-\alpha/\beta},0) && (x\to+\infty).
\end{aligned}
$$

The surface energy $\sigma_{ns}$ is the infimum of the excess Gibbs energy
per unit area

$$
\int_{\mathbb R}\left[
\alpha|\psi|^2+\frac{\beta}{2}|\psi|^4+
\frac{\hbar^2|\psi'|^2+(q^*)^2 A^2|\psi|^2}{2m^*}+
\frac{(B-B_c)^2}{2\mu_0}\right]dx
$$

over $C^1$ profiles $\psi:\mathbb R\to\mathbb C$ and $A:\mathbb R\to\mathbb R$
with these limits and absolutely integrable energy density.

The surface energy is positive for $\kappa_{\mathrm{GL}}<1/\sqrt{2}$ (Type I),
zero at the Bogomolny self-dual point $\kappa_{\mathrm{GL}}=1/\sqrt{2}$ and
negative for $\kappa_{\mathrm{GL}}>1/\sqrt{2}$ (Type II).

## Depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)

## Expansion

Separate the dimensionless wall equations and their first integral, existence
of a minimizing wall, the Bogomolny square identity at $1/\sqrt{2}$ and strict
monotonicity of the wall energy in $\kappa_{\mathrm{GL}}$ in units of
$B_c^2\lambda_{\mathrm{GL}}/\mu_0$.

## Sources

- A. A. Abrikosov, "On the magnetic properties of superconductors of the second group", *Soviet Physics JETP* 5, 1174–1182 (1957).
- E. B. Bogomolny, "Stability of classical solutions", *Soviet Journal of Nuclear Physics* 24, 449–454 (1976).
- E. Sandier and S. Serfaty, *Vortices in the Magnetic Ginzburg–Landau Model* (Birkhäuser, 2007), Chapters 1–2, [doi.org](https://doi.org/10.1007/978-0-8176-4550-2).
