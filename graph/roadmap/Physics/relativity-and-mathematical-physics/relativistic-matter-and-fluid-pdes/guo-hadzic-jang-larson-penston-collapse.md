# Guo–Hadžić–Jang Larson–Penston self-similar gravitational collapse theorem

The isothermal Euler–Poisson system of a self-gravitating gas admits a smooth, radially symmetric, self-similar solution that collapses to infinite central density in finite time, the Larson–Penston solution used as the standard model of star formation.

Setting: Newtonian gravity with $G=1$; a gas of density $\rho\ge 0$, velocity $\mathbf{u}$ and pressure $p$ with isothermal equation of state normalized to unit sound speed, $p=\rho$, obeys the Euler–Poisson system

$$
\partial_t\rho+\nabla\cdot(\rho\mathbf{u})=0,\qquad \rho\left(\partial_t\mathbf{u}+(\mathbf{u}\cdot\nabla)\mathbf{u}\right)+\nabla p+\rho\nabla\Phi=0,\qquad \Delta\Phi=4\pi\rho,\qquad p=\rho,
$$

on $\mathbb{R}^3$. Radially symmetric self-similar solutions collapsing at $t=0$ are sought in the form

$$
\rho(t,x)=\frac{1}{(-t)^2}\,\tilde\rho(y),\qquad \mathbf{u}(t,x)=\tilde u(y)\,\frac{x}{r},\qquad y=\frac{r}{-t},\qquad r=|x|,\qquad t<0,
$$

with $\mathbf{u}(t,0)=0$, which reduces the system to a non-autonomous ordinary differential equation system for $(\tilde\rho,\tilde u)$ on $y\in[0,\infty)$, singular on the sonic line $(\tilde u(y)+y)^2=1$.

**Theorem (Guo–Hadžić–Jang 2021).** There exists a real-analytic solution $(\tilde\rho,\tilde u)$ of the self-similar system on $[0,\infty)$ with $\tilde\rho>0$ and $\tilde u(0)=0$ (regularity at the centre), which meets the sonic line at exactly one point $y_{\ast}>0$ and is real-analytic across it, and for which $y^2\tilde\rho(y)$ and $\tilde u(y)$ converge to finite non-zero limits as $y\to\infty$. The corresponding $(\rho,\mathbf{u})$ is a smooth radially symmetric solution of the isothermal Euler–Poisson system for $t<0$ whose central density $\rho(t,0)=\tilde\rho(0)(-t)^{-2}$ blows up as $t\to 0^-$, while at each fixed $r>0$ the density converges to a profile proportional to $r^{-2}$; this is the Larson–Penston collapsing solution. Guo, Hadžić, Jang and Schrecker (2022) constructed analogous smooth self-similar collapsing solutions for polytropic gases $p=K\rho^\gamma$ in the whole supercritical range $1< \gamma< \frac43$, a different equation of state from the isothermal one treated here.

## Depends on

- [Lane–Emden equation](../../astrophysics/stellar-structure/lane-emden-equation.md)

## Proof depends on

None.

## Expansion

(1) Derive the self-similar reduction of the radial isothermal Euler–Poisson system, eliminating the potential through the enclosed mass, and identify the sonic line where the system is singular; (2) analyze the sonic point: show that analytic solutions through a sonic point are determined by the location $y_{\ast}$ and a choice of branch, and construct them by power series with convergence estimates; (3) construct the local solution near the centre $y=0$ with $\tilde u(0)=0$ and its dependence on $\tilde\rho(0)$; (4) prove, by a continuity and shooting argument with monotonicity invariants and upper and lower barrier solutions, that for some $y_{\ast}$ the solution from the sonic point reaches the centre regularly; (5) continue the solution from the sonic point to $y=\infty$ in the supersonic region and derive the far-field asymptotics; (6) translate back to $(\rho,\mathbf{u})$ and verify smoothness for $t<0$ and the blow-up at $t=0$.

## Sources

- Y. Guo, M. Hadžić and J. Jang, Larson–Penston self-similar gravitational collapse, Communications in Mathematical Physics 386 (2021), 1551–1601, doi:10.1007/s00220-021-04175-y.
- Y. Guo, M. Hadžić, J. Jang and M. Schrecker, Gravitational collapse for polytropic gaseous stars: self-similar solutions, Archive for Rational Mechanics and Analysis 246 (2022), 957–1066.
