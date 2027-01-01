# Lebowitz–Penrose rigorous van der Waals–Maxwell Kac limit theorem

For particles with a hard-core reference interaction plus a weak attractive tail of range $\gamma^{-1}$, the free energy density in the limit $\gamma\to0^+$, taken after the thermodynamic limit, is the convex envelope of the reference free energy minus $a\rho^2$: van der Waals theory with Maxwell's equal-area rule.

Fix $d\ge1$, an inverse temperature $\beta>0$ and a hard-core diameter $r_0>0$. Let the reference potential $q:(0,\infty)\to\mathbb{R}\cup\{+\infty\}$ be measurable with $q(r)=+\infty$ for $r<r_0$, $q$ bounded on $[r_0,\infty)$, and $|q(r)|\le Cr^{-d-\varepsilon}$ for $r\ge r_1$, for some $C,\varepsilon,r_1>0$. Let the Kac tail $\varphi:[0,\infty)\to(-\infty,0]$ be bounded, not almost everywhere zero, Riemann integrable on compact sets, with $|\varphi(r)|\le C(1+r)^{-d-\varepsilon}$, and put

$$a:=-\frac12\int_{\mathbb{R}^d}\varphi(|x|)\,dx>0 .$$

For $\gamma>0$ the pair potential is $w_\gamma(r)=q(r)+\gamma^d\varphi(\gamma r)$. For a cube $\Lambda\subset\mathbb{R}^d$ and $N\ge0$ let $Z_\Lambda(N,\gamma)=\frac1{N!}\int_{\Lambda^N}\exp\bigl(-\beta\sum_{1\le i<j\le N}w_\gamma(|x_i-x_j|)\bigr)\,dx_1\cdots dx_N$, and define the free energy density

$$f_\gamma(\rho)=\lim_{|\Lambda|\to\infty,\;N/|\Lambda|\to\rho}\Bigl(-\frac1{\beta|\Lambda|}\ln Z_\Lambda(N,\gamma)\Bigr),\qquad 0<\rho<\rho_{\mathrm{cp}},$$

where $\rho_{\mathrm{cp}}$ is the close-packing density of hard spheres of diameter $r_0$; the limit exists and is convex in $\rho$. Let $f_0$ be the same limit for the reference potential $q$ alone.

*Theorem.* For every $\rho\in(0,\rho_{\mathrm{cp}})$,

$$\lim_{\gamma\to0^+}f_\gamma(\rho)=\operatorname{CE}\bigl[f_0(\rho)-a\rho^2\bigr],$$

where $\operatorname{CE}[g]$ is the convex envelope (largest convex minorant) of $g$ on $(0,\rho_{\mathrm{cp}})$. Where $f_0-a\rho^2$ is not convex, the limiting free energy is affine on the corresponding interval, the limiting pressure $p=\rho f'-f$ is constant there, and the endpoints of that interval are the coexisting vapor and liquid densities given by Maxwell's equal-area construction. For $d=1$ with pure hard rods ($q=+\infty$ on $(0,r_0)$, $q=0$ otherwise), $\rho\,\partial_\rho(f_0-a\rho^2)-(f_0-a\rho^2)=\frac{\rho}{\beta(1-r_0\rho)}-a\rho^2$ is exactly the van der Waals pressure with $b=r_0$.

## Context

Graduate statistical mechanics. This is a rigorous derivation of van der Waals theory with the Maxwell rule. The order of limits is essential: the convexification comes from phase separation on scales much larger than the interaction range $\gamma^{-1}$, which is only available after the thermodynamic limit.

## Depends on

- [Van der Waals pressure](../../Chemistry/chemical-thermodynamics/equations-of-state-of-gases/vd-wpressure.md)
- [Ruelle's theorem on existence of thermodynamic pressure](../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md)

## Proof depends on

- [Ruelle's theorem on existence of thermodynamic pressure](../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md)
- [Ruelle stability, superstability, and temperedness of pair potentials](../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md)

## Expansion

Partition $\Lambda$ into cells of side $\ell$ with $r_0\ll\ell\ll\gamma^{-1}$. Upper bound on $f_\gamma$: restrict the integral to configurations with prescribed cell occupations and with empty corridors between the cells, wide on the scale of $q$ and narrow compared with $\ell$, so that $q$ between different cells is negligible, approximate the tail energy by $\frac12\sum_{c,c'}\gamma^d\varphi(\gamma|c-c'|)N_cN_{c'}$ with an error that is small in $\ell\gamma$, use $f_0$ on each cell, and optimize over two-density profiles to reach the convex envelope. Lower bound: keep the reference interaction $q$ unchanged, bound only the tail of each pair from below by its infimum over the two cells, use convexity of $f_0$ and a variational argument over occupation profiles. A good expansion adds planned pages for thermodynamic limit of the canonical free energy for hard-core tempered potentials with convexity in $\rho$, the convex envelope of a function on an interval, and the Riemann-sum control of the Kac tail.

## Sources

- J. L. Lebowitz and O. Penrose, *Rigorous treatment of the van der Waals–Maxwell theory of the liquid-vapor transition*, Journal of Mathematical Physics 7 (1966), no. 1, 98–113, doi:10.1063/1.1704821.
