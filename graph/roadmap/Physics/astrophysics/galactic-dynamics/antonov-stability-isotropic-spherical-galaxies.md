# Antonov's laws and nonlinear stability of isotropic spherical galaxies

Spherical galaxies whose distribution function is a decreasing function of energy alone are stable. Antonov's variational analysis gave an energy estimate for non-radial perturbations modulo translations, the Doremus–Feix–Baumann theorem added radial perturbations, energy–Casimir methods gave nonlinear stability for large classes of models, and Lemou, Méhats and Raphaël proved nonlinear orbital stability for every such model.

Setting: The gravitational Vlasov–Poisson system for $f(t,\mathbf x,\mathbf v)\ge0$ on $\mathbb R^3\times\mathbb R^3$ is

$$
\partial_tf+\mathbf v\cdot\nabla_{\mathbf x}f-\nabla U_f\cdot\nabla_{\mathbf v}f=0,\qquad \Delta U_f=4\pi G\rho_f,\qquad \rho_f=\int f\,d\mathbf v,
$$

with conserved energy $\mathcal H(f)=\frac12\iint|\mathbf v|^2f-\frac{1}{8\pi G}\int|\nabla U_f|^2$ and Casimirs $\iint\beta(f)$. A steady state is isotropic and decreasing if $Q=F(E)$ with $E=\frac12|\mathbf v|^2+U_Q(\mathbf x)$, where $F:\mathbb R\to[0,\infty)$ is continuous, $E_0<0$, $F$ vanishes for $E\ge E_0$, is $C^1$ on $(-\infty,E_0)$ with $F'<0$ there, and $Q$ is nonzero and compactly supported.

**Theorem (Antonov 1960; Guo–Rein 2001; Lemou–Méhats–Raphaël 2012).** Let $Q=F(E)$ be an isotropic decreasing steady state.

1. Linear stability: the second variation of the energy–Casimir functional at $Q$ is nonnegative on dynamically accessible perturbations, with infinitesimal translations as neutral directions; this estimate alone does not bound drift under a Galilean boost; for non-radial perturbations this is Antonov's law, and for radial perturbations the Doremus–Feix–Baumann theorem.
2. Nonlinear stability of minimizers (Guo–Rein): steady states obtained as minimizers of energy–Casimir functionals under a mass constraint, including isotropic polytropes, are nonlinearly stable under general perturbations, up to translations.
3. Orbital stability of all decreasing models (Lemou–Méhats–Raphaël): for every $M>0$ and $\varepsilon>0$ there is $\eta>0$ such that, for every $f_0\ge0$ with $f_0\in L^1\cap L^\infty(\mathbb R^6)$, $|\mathbf v|^2f_0\in L^1$, $\|f_0-Q\|_{L^1}\le\eta$, $\mathcal H(f_0)\le\mathcal H(Q)+\eta$ and $\|f_0\|_{L^\infty}\le\|Q\|_{L^\infty}+M$, every weak solution $f(t)$ with initial datum $f_0$ admits a translation shift $\mathbf z(t)$ with $\|(1+|\mathbf v|^2)(f(t,\mathbf x,\mathbf v)-Q(\mathbf x-\mathbf z(t),\mathbf v))\|_{L^1}\le\varepsilon$ for all $t\ge0$.

## Depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)
- [Eddington's Abel inversion theorem for isotropic spherical galaxies](eddington-abel-inversion-formula.md)

## Proof depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)
- [Pfaffelmoser–Lions–Perthame global regularity for 3D Vlasov–Poisson](pfaffelmoser-lions-perthame-vlasov-poisson.md)

## Expansion

1. Define dynamically accessible perturbations through generating functions $g$ via $\delta f=\{g,Q\}$ and compute the second variation of $\mathcal H$ plus a Casimir.
2. Prove Antonov's inequality: for odd-in-velocity generating functions the second variation is bounded below by a nonnegative quadratic form when $F'<0$, positive only modulo translations, since the generating functions linear in velocity that generate them are zero modes (the Antonov–Lebovitz argument relating stellar and barotropic stability).
3. Treat radial perturbations with the Doremus–Feix–Baumann argument.
4. Set up the energy–Casimir variational problem with mass constraint, prove existence of minimizers by concentration-compactness, and identify minimizers with isotropic decreasing steady states.
5. Use global existence of solutions and conservation laws to turn the variational characterization into nonlinear stability up to translations.
6. For general decreasing $F$, use generalized symmetric rearrangement with respect to the microscopic energy, as in Lemou–Méhats–Raphaël, to reduce to a one-dimensional variational problem and obtain orbital stability.

## Sources

- Y. Guo and G. Rein, "Isotropic steady states in galactic dynamics," Communications in Mathematical Physics 219 (2001), 607–629. Nonlinear stability of energy–Casimir minimizers.
- M. Lemou, F. Méhats and P. Raphaël, "Orbital stability of spherical galactic models," Inventiones Mathematicae 187 (2012), 145–194. Nonlinear orbital stability of all isotropic decreasing models.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 5.4 "The energy principle and secular stability", Section 5.5 "The response of spherical systems", Appendix H "The Antonov–Lebovitz theorem" and Appendix I "The Doremus–Feix–Baumann theorem".
