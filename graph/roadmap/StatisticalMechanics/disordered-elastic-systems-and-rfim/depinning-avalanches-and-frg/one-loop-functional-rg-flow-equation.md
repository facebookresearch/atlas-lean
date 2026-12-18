# One-loop functional RG flow equation for the disorder correlator

At one loop, the functional renormalization group evolves the potential correlator $R$ of a disordered elastic manifold, and its force correlator $\Delta = -R''$, by explicit nonlinear equations in a flow parameter $\ell$, without and with the rescaling that makes them dimensionless.

**Definition (Fisher; Wiese).** Let $d$ be the internal dimension of the manifold, $\varepsilon = 4 - d$, and $\zeta \in \mathbb R$ a roughness exponent. For families $(R_\ell)_{\ell \ge 0}$ of even functions of $u \in \mathbb R$, twice differentiable in $u$:

- the *one-loop flow without rescaling* is

    $$\partial_\ell R_\ell(u) = \frac12 R_\ell''(u)^2 - R_\ell''(u)\, R_\ell''(0);$$

- the *one-loop flow with rescaling*, at roughness exponent $\zeta$, is

    $$\partial_\ell \tilde R_\ell(u) = (\varepsilon - 4\zeta)\, \tilde R_\ell(u) + \zeta u\, \tilde R_\ell'(u) + \frac12 \tilde R_\ell''(u)^2 - \tilde R_\ell''(u)\, \tilde R_\ell''(0).$$

For the force correlators $\Delta_\ell = -R_\ell''$ and $\tilde\Delta_\ell = -\tilde R_\ell''$ of families four times differentiable in $u$, applying $-\partial_u^2$ to these equations gives the *one-loop flows of the force correlator*

$$
\partial_\ell \Delta_\ell(u) = -\partial_u^2\, \frac12 \bigl[\Delta_\ell(u) - \Delta_\ell(0)\bigr]^2
$$

without rescaling, and

$$
\partial_\ell \tilde\Delta_\ell(u) = (\varepsilon - 2\zeta)\, \tilde\Delta_\ell(u) + \zeta u\, \tilde\Delta_\ell'(u) - \partial_u^2\, \frac12 \bigl[\tilde\Delta_\ell(u) - \tilde\Delta_\ell(0)\bigr]^2
$$

with rescaling. A *fixed point* of the flow with rescaling is a $\tilde\Delta$ for which the right-hand side of the last equation vanishes.

## Depends on

- [Random-bond and random-field disorder correlators](../elastic-interfaces-and-imry-ma/random-bond-and-random-field-correlators.md): the potential correlator $R$ and the force correlator $\Delta = -R''$

## Proof depends on

None: a definition has no proof.

## Background

- [Statistical tilt symmetry of the elastic free energy](../elastic-interfaces-and-imry-ma/statistical-tilt-symmetry-elastic-free-energy.md): why the elastic constant does not renormalize; Wiese 2022, §2.3, draws the same conclusion for the mass of the confining potential, so that the flow acts on the disorder alone

## Remarks

The source's claims beyond the statement above. "We can now study its flow, by taking a derivative w.r.t. $m$, and replacing on the r.h.s. $R_0$ with $R$, as given by the above equation." (§2.2), where the above equation is the one-loop correction $R(u) = R_0(u) + \bigl[\frac12 R_0''(u)^2 - R_0''(u) R_0''(0)\bigr] I_1 + \dots$ of the bare correlator $R_0$, (60), with $I_1$ the one-loop integral (58). "To arrive at a fixed point one needs to rescale both $R$ and $u$, in order to make them dimensionless." (§2.2). "This is the functional RG flow equation for the renormalized dimensionless disorder $\tilde R(u)$, first derived in Ref. [119] within the Wilson scheme." (§2.2), where [119] is D. S. Fisher, "Interface fluctuations in disordered systems: $5 - \varepsilon$ expansion", *Physical Review Letters* 56 (1986). "The RG flow equation (64) is at this order independent of the RG scheme. Universal quantities are scheme-independent to all orders" (§2.2, footnote 13).

## Sources

- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648): §2.2, (57)–(64), and §2.4, (68)–(69) (not read; unverified). Section and equation numbers are those of [arXiv:2102.01215v3](https://arxiv.org/abs/2102.01215v3), the version whose arXiv listing gives this journal reference; the published text was not read. The source parameterizes the flow without rescaling by $I_1$, writing $\partial_\ell R(u) := -\frac{\partial}{\partial I_1} R(u) = \frac12 R''(u)^2 - R''(u) R''(0)$ in (62); by (60) the right-hand side is $\frac{\partial}{\partial I_1} R(u)$, so that $\ell$ increases with $I_1$, that is, as the mass $m$ of the confining potential decreases. The flow with rescaling is (64), with $\partial_\ell := -m \frac{\partial}{\partial m}$ for the dimensionless correlator $\tilde R(u) := \varepsilon I_1 m^{4\zeta} R(u m^{-\zeta})$, (63).
- D. S. Fisher, "Interface Fluctuations in Disordered Systems: $5 - \varepsilon$ Expansion and Failure of Dimensional Reduction", *Physical Review Letters* 56 (1986), 1964–1967, [doi:10.1103/PhysRevLett.56.1964](https://doi.org/10.1103/PhysRevLett.56.1964), which the review credits with the first derivation. It was not read.
