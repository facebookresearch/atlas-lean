# Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit

The bounded-kernel hydrodynamic limit combines compactness of renormalized Boltzmann fluctuations with nonlinear tail estimates, velocity averaging, relaxation to local infinitesimal Maxwellians, and acoustic cancellation.

Assume (H1)–(H2), and let $F_\varepsilon$ be renormalized solutions relative to $M$ that satisfy the relative-entropy inequality, with

$$
\sup_{\varepsilon>0}\frac1{\varepsilon^2}H(F_\varepsilon^{\mathrm{in}}\mid M)<\infty.
$$

Set

$$
G_\varepsilon=\frac{F_\varepsilon}{M},
\qquad
g_\varepsilon=\frac{F_\varepsilon-M}{\varepsilon M},
\qquad
q_\varepsilon=\frac{G_\varepsilon'G_{\varepsilon1}'-G_\varepsilon G_{\varepsilon1}}{\varepsilon^2}.
$$

The Bardos–Golse–Levermore compactness theorem recorded as Theorem 11.1 gives, for each $\gamma\in\Upsilon$, relative compactness of $g_\varepsilon$ in weak $L^1_{\mathrm{loc}}(dt\,dx;L^1((1+|v|^2)M\,dv))$ and of $\gamma(G_\varepsilon)q_\varepsilon$ in weak $L^1_{\mathrm{loc}}(dt\,dx;L^1((1+|v|^2)\,d\mu))$. Every limit of $g_\varepsilon$ has the local infinitesimal-Maxwellian form

$$
g=\rho+u\cdot v+\theta\frac{|v|^2-3}{2},
\qquad
\nabla_x\cdot u=0,
\qquad
\rho+\theta=0.
$$

For simultaneous limits $g$ and $q$ along a subsequence $\varepsilon_j\downarrow0$,

$$
\iint\!\phi(v)q\,d\mu
 =\frac14\iint\!(\phi+\phi_1-\phi'-\phi_1')q\,d\mu
$$

for every $\phi\equiv\phi(v)$ for which both integrals converge absolutely, and

$$
v\cdot\nabla_xg
 =\iint q\,b(v-v_1,\omega)\,d\sigma_{v,v_1}(\omega)M_1\,dv_1.
$$

For almost every $t>0$, the same limit satisfies

$$
\begin{aligned}
&\frac12\int_{\mathbb R^3}\left(\rho(t)^2+|u(t)|^2+\frac32\theta(t)^2\right)dx\\
&\quad+\frac12\int_0^t\!\int_{\mathbb R^3}
 \left(\nu|\nabla_xu+(\nabla_xu)^T|^2+5\kappa|\nabla_x\theta|^2\right)dx\,ds\\
&\le\liminf_{j\to\infty}\frac1{\varepsilon_j^2}
 H(F_{\varepsilon_j}^{\mathrm{in}}\mid M).
\end{aligned}
$$

The limit is determined only for almost every time. If $\rho$, $u$ and $\theta$ have representatives that are weakly continuous in time with values in $L^2(\mathbb R^3)$, the bound holds for these at every $t>0$, because the left side is weakly lower semicontinuous.

The theorem was proved by Bardos–Golse–Levermore for the torus; Golse–Saint-Raymond record it without proof and state that the proof adapts to $\mathbb R^3$.

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the kinetic solution family and the relative-entropy inequality
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): (H1)–(H2), $d\mu$, and the infinitesimal-Maxwellian nullspace
- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): $\Upsilon$ and the truncations used in the nonlinear estimates

## Expansion

Split the argument into source-faithful pages for: the entropy-dissipation and collision-integrand estimates of Proposition 2.3; sharp-part decay and weighted tails in Proposition 3.4 and Corollary 3.5; the $L^1$ velocity-averaging and translation-compactness estimates of Proposition 3.8 and Corollary 3.9; relaxation to a local infinitesimal Maxwellian and quadratic flux identification in Lemmas 5.3–5.4 and Corollary 5.5; the Dunford–Pettis multiplier lemma 14.1; the Bardos–Golse–Levermore theorem and its $\mathbb R^3$ adaptation; and the Lions–Masmoudi acoustic compensated-compactness lemma 13.1 used in Corollary 5.7.

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Propositions 2.3, 3.4, and 3.8; Corollaries 3.5, 3.9, 5.5, and 5.7; Lemmas 5.3–5.4, 13.1, and 14.1; and Theorem 11.1, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
- C. Bardos, F. Golse, and C. D. Levermore, "Fluid dynamic limits of kinetic equations II: Convergence proofs for the Boltzmann equation", *Communications on Pure and Applied Mathematics* 46 (1993), 667–753, [doi:10.1002/cpa.3160460503](https://doi.org/10.1002/cpa.3160460503).
