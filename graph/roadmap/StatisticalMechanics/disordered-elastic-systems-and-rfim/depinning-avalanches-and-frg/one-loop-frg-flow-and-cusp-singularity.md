# One-loop functional RG flow and the disorder-correlator cusp singularity

Under the one-loop functional renormalization group (FRG) equation in $d = 4 - \varepsilon$ dimensions, any smooth bare force correlator $\Delta_0(u)$ with $-\Delta_0''(0) > 0$ develops a finite-scale blow-up of $-\Delta_\ell''(0)$ at the Larkin scale $\ell_c$, forming a linear cusp at $u = 0$.

Consider a $d$-dimensional scalar ($N = 1$) elastic interface in random-bond or random-field disorder near the upper critical dimension $d = 4 - \varepsilon$ ($\varepsilon > 0$), with renormalized dimensionless force correlator $\Delta_\ell(u) = -R_\ell''(u)$ flowing with logarithmic length scale $\ell = \log(L / a) \ge 0$ (or equivalently the mass-cutoff flow $\Delta_m(u)$ as $m \downarrow 0$).

**Theorem (Fisher, 1986; Chauve–Le Doussal–Wiese, 2000/2001; Le Doussal–Wiese–Chauve, 2002).**

1. (One-loop FRG flow equation.) In $d = 4 - \varepsilon$ dimensions with roughness rescaling exponent $\zeta$, the one-loop functional renormalization group PDE for the dimensionless force correlator $\Delta_\ell(u)$ is

    $$
    \partial_\ell \Delta_\ell(u) = (\varepsilon - 2\zeta)\, \Delta_\ell(u) + \zeta u\, \Delta_\ell'(u) - \frac{d^2}{du^2}\left[\frac{1}{2}\bigl(\Delta_\ell(u) - \Delta_\ell(0)\bigr)^2\right],
    $$

    where the nonlinear term expands as $-\bigl(\Delta_\ell(u) - \Delta_\ell(0)\bigr) \Delta_\ell''(u) - \bigl(\Delta_\ell'(u)\bigr)^2$.

2. (Finite-scale blow-up and breakdown of analyticity at the Larkin scale.) Suppose the initial correlator $\Delta_0$ is $C^4$, even, with $\Delta_0'(0) = 0$ and curvature $c_0 := -\Delta_0''(0) > 0$. Differentiating the PDE twice in $u$ and evaluating at $u = 0$ on any smooth even solution cancels the $\zeta$-dependent linear terms identically ($(\varepsilon - 2\zeta)\Delta_\ell''(0) + 2\zeta \Delta_\ell''(0) = \varepsilon \Delta_\ell''(0)$) for **every** $\zeta \in \mathbb{R}$, yielding the closed Riccati ODE for $y(\ell) := -\Delta_\ell''(0)$:

    $$
    y'(\ell) = \varepsilon y(\ell) + 3\, y(\ell)^2.
    $$

    Because $y(0) = c_0 > 0$, the solution blows up in finite RG time $\ell_c = \frac{1}{\varepsilon} \log\bigl(1 + \frac{\varepsilon}{3 c_0}\bigr)$ (and $\ell_c = \frac{1}{3 c_0}$ in the $\varepsilon \downarrow 0$ limit), matching the Larkin length $L_c \asymp a e^{\ell_c}$ up to a dimensionless constant.

3. (Linear cusp singularity and failure of dimensional reduction.) Beyond $\ell_c$, the physical weak solution (matching the exact zero-temperature renormalized pinning-force correlator of the effective potential) develops a non-analytic *linear cusp* at the origin:

    $$
    \Delta_\ell(u) = \Delta_\ell(0) - \sigma_\ell\, |u| + O(u^2) \qquad \text{as } u \to 0, \qquad \sigma_\ell := -\Delta_\ell'(0^+) > 0.
    $$

    The nonzero right-derivative $|\Delta_\ell'(0^+)| > 0$ directly measures the avalanche/shock density (via $\sigma_\ell \propto \mathbb{E}[S^2]/(2\mathbb{E}[S])$) and breaks naive dimensional reduction ($\zeta = (4-d)/2$), yielding nontrivial $O(\varepsilon)$ fixed points for both random-bond and random-field depinning and equilibrium.

## Depends on

- [Random-bond and random-field disorder correlators](../elastic-interfaces-and-imry-ma/random-bond-and-random-field-correlators.md): force correlator $\Delta(u) = -R''(u)$ of random-bond and random-field disorder
- [Larkin random-force model and the Larkin length](../elastic-interfaces-and-imry-ma/larkin-model-and-larkin-length.md): Larkin length $L_c$ marking the onset of metastability
- [Exact avalanche-size distribution of the Brownian Force Model](bfm-exact-avalanche-size-distribution.md): mean-field avalanche scale $S_m = \sigma / m^4$ linked to the cusp slope $|\Delta'(0^+)|$

## Proof depends on

- [Random-bond and random-field disorder correlators](../elastic-interfaces-and-imry-ma/random-bond-and-random-field-correlators.md): evenness and smoothness of the bare correlator $\Delta_0$ at $u = 0$
- [Statistical tilt symmetry of the elastic free energy](../elastic-interfaces-and-imry-ma/statistical-tilt-symmetry-elastic-free-energy.md): non-renormalization of the elastic modulus $\kappa$ fixing the one-loop rescaling
- [One-loop functional RG flow equation for the disorder correlator](one-loop-functional-rg-flow-equation.md): the flow equations of item 1
- [Blow-up of the force-correlator curvature at the Larkin scale](force-correlator-curvature-blow-up-at-the-larkin-scale.md): the blow-up of item 2 along the flow without rescaling
- [Random-field fixed point of the one-loop functional RG](random-field-fixed-point-of-the-one-loop-frg.md): the random-field fixed point behind item 3

## Expansion

Break into what the pages above leave: (1) the closed Riccati equation $y' = \varepsilon y + 3y^2$ for $y(\ell) = -\Delta_\ell''(0)$ along the flow with rescaling, and its blow-up scale $\ell_c = \frac1\varepsilon \log\bigl(1 + \frac{\varepsilon}{3c_0}\bigr)$, of item 2, from the flow with rescaling as the blow-up page does for the flow without it; (2) the non-perturbative definition of the renormalized force correlator $\Delta_m(u - u') = m^4 L^d \operatorname{Cov}(u_m(w), u_m(w'))$ through the parabolic-well effective action (Wiese 2022, §2.11), and its cusp beyond the Larkin scale in item 3; (3) existence and uniqueness of the cusped fixed points, random-field ($\zeta = \varepsilon/3$) and random-bond ($\zeta_{\mathrm{RB}} = 0.208298\varepsilon$, found numerically in Wiese 2022, §2.7); (4) the link between $-\Delta_m'(0^+)$ and the second moments of shocks and avalanches (Wiese 2022, §2.10).

## Sources

- D. S. Fisher, "Interface Fluctuations in Disordered Systems: $5 - \varepsilon$ Expansion and Failure of Dimensional Reduction", *Physical Review Letters* 56 (1986), 1964–1967, [doi:10.1103/PhysRevLett.56.1964](https://doi.org/10.1103/PhysRevLett.56.1964).
- P. Chauve, P. Le Doussal, and K. J. Wiese, "Renormalization of Pinned Elastic Systems: How Does It Work Beyond One Loop?", *Physical Review Letters* 86 (2001), 1785–1788, [doi:10.1103/PhysRevLett.86.1785](https://doi.org/10.1103/PhysRevLett.86.1785).
- P. Le Doussal, K. J. Wiese, and P. Chauve, "Two-loop functional renormalization group theory of the depinning transition", *Physical Review B* 66 (2002), 174201, §II–III, [doi:10.1103/PhysRevB.66.174201](https://doi.org/10.1103/PhysRevB.66.174201).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §§2.2–2.11 and §§3.4–3.5, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648) (not read; unverified). Section numbers here and in the Expansion are those of [arXiv:2102.01215v3](https://arxiv.org/abs/2102.01215v3), the version whose arXiv listing gives this journal reference; the published text was not read.
