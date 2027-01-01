# Linear stability of the Schwarzschild exterior to gravitational perturbations

Solutions of the linearized vacuum Einstein equations around a Schwarzschild black hole remain uniformly bounded and decay inverse-polynomially to a linearized Kerr solution, after modding out pure gauge perturbations.

Consider the vacuum Einstein equations $\operatorname{Ric}(g) = 0$ linearized around the Schwarzschild exterior spacetime $(M_{\mathrm{ext}}, g_M)$ of mass $M > 0$, formulated in double-null gauge (in terms of linearized metric, Ricci-coefficient, and null-curvature quantities). Two distinguished classes of non-decaying linear solutions exist: (a) pure linearized diffeomorphisms (gauge modes), and (b) the four-parameter family of linearized Kerr perturbations (mass shift $\delta M$ and three angular-momentum parameters $\delta a_i$, supported in spherical harmonics $\ell = 0, 1$).

**Theorem (Dafermos–Holzegel–Rodnianski 2019).** Every smooth solution to the linearized vacuum Einstein equations on the Schwarzschild exterior arising from regular asymptotically flat initial data on a horizon-penetrating spacelike slice $\Sigma_0$ satisfies:

1. **Teukolsky–Regge–Wheeler decoupling:** The gauge-invariant extreme null Weyl curvature components $\alpha$ and $\underline{\alpha}$ (spin $\pm 2$) satisfy decoupled Teukolsky equations, which transform via explicit differential Chandrasekhar operators into the tensorial Regge–Wheeler equation for symmetric traceless $S^2_{u, v}$ $2$-tensors $\Psi$ (with $\Omega^2 = 1 - \frac{2M}{r}$):

$$
\Omega \not\!\nabla_3(\Omega \not\!\nabla_4 \Psi) - \Omega^2 \not\!\Delta \Psi + \Omega^2 \left(\frac{4}{r^2} - \frac{6M}{r^3}\right) \Psi = 0.
$$

2. **Boundedness and decay:** After subtracting an explicit linearized Kerr solution (determined uniquely from the initial data) and passing to an initial-data-normalized double-null gauge, every linearized metric, connection, and curvature component remains uniformly bounded up to $\mathcal{H}^+$ and decays inverse-polynomially in time.

## Depends on


- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [The weighted tensor Regge–Wheeler equation](schwarzschild-tensor-regge-wheeler.md)
- [The spin +2 physical-space Chandrasekhar operator](spin-plus-two-chandrasekhar-map.md)

## Proof depends on


- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Angular pure-gauge perturbations of Schwarzschild](schwarzschild-angular-pure-gauge.md)
- [The spherically symmetric Schwarzschild mass mode](schwarzschild-linearized-mass-mode.md)

## Expansion

1. Derive the linearized double-null structure and Bianchi equations. Construct the residual null-coordinate pure-gauge families, construct the three rotational linearized Kerr modes, and identify the normalized $\ell=0,1$ projection with the full four-parameter reference Kerr family.
2. Derive the spin-$\pm2$ Teukolsky equations for the gauge-invariant extreme curvature components $\alpha$ and $\underline{\alpha}$. Give the spin-$-2$ physical-space Chandrasekhar operator and prove that each spin's operator, with the corresponding rescaling, sends Teukolsky solutions to solutions of the weighted tensor Regge–Wheeler equation.
3. Prove the Regge–Wheeler boundedness, Morawetz, and $r^p$ estimates leading to polynomial decay, and the transport estimates transferring that control back to $\alpha$ and $\underline{\alpha}$.
4. Prove the elliptic Hodge estimates on the symmetry spheres, the initial-data gauge normalization for boundedness, and the additional horizon renormalization for decay. Use these steps to recover boundedness and decay of the full system, including all linearized Ricci coefficients and metric perturbations.

## Sources

- M. Dafermos, G. Holzegel and I. Rodnianski, "The linear stability of the Schwarzschild solution to gravitational perturbations", *Acta Mathematica* 222 (2019), 1–214. https://doi.org/10.4310/ACTA.2019.v222.n1.a1, Theorem 1 and §§1–14 (complete proof of linear gravitational stability of Schwarzschild).
